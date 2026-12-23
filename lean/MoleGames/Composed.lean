import MoleGames.Moderation.Theorems
import MoleGames.Moderation.Frame
import MoleGames.Credential.Theorems
import MoleGames.Lens
import VCVio.OracleComp.SimSemantics.Append.Core

/-!
# The credential game and the moderation game, composed

In the separate moderation game the adversary picks any nullifier and the Moderator accepts it
if it is new there. Here it must instead show a VOLE credential presentation that the
Moderator's VOLE-ACT key accepts. The Moderators are the same parties in both games: Moderator
`mk i` holds MAC key `i` (shared with its RPs) and VOLE-ACT key `sks (mk i)`.

The adversary drives:

* `mod t`: any moderation query except a raw presentation (which is rejected);
* `spend r n o sc nf pres d`: a Client spends at RP `r`: RP `r`'s Moderator `m` rejects a
  nullifier it has already accepted, checks the presentation `pres` with its VOLE-ACT key, with
  the spend context `sc` as the presentation context, and then runs the moderation
  presentation; if that returns a receipt, the Moderator records the presentation;
* `issue`, `honestRequest`, `corruptMod`: the credential game's queries. `corruptMod m` leaks
  Moderator `m`'s credential key; the keys of its RPs leak with `mod (corrupt r)` for each of
  them, as with Tamarin's `CorruptModerator`.

The invariant `JInv` is the moderation invariant on the moderation side, the credential
invariant on the credential side, and `Link`: the presentations the Moderators accepted in the
moderation log are exactly those in the credential log. So every moderation theorem holds as
before, and the credential bounds S4 and S6 now speak about the presentations the moderation
protocol accepted.

The bounds are on the events of the joint experiment that the single-primitive games use: a
MAC forgery or tag collision (`forged`, `collided`) and a VOLE-ACT one-more or honest-nullifier
forgery (`oneMore`, `honestForged`), each raised only by a query of the adversary's that breaks
that primitive. The two key families are sampled independently, and each primitive's oracles
touch only its own state (`run_onFst`, `run_onSnd`), which is the standard argument that each
event's probability is that primitive's advantage against an adversary that runs the other
primitive itself. That last step is not formalized yet; it needs the reductions to sample the
other primitive's keys, which VCV-io allows through a uniform-sampling oracle (`unifSpec`).
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Composed

variable {M R N T I K SK Req Resp Pres : Type}

/-- Both primitives' oracles. -/
@[reducible] def JSpec (M R N T I SK Req Resp Pres : Type) :=
  AuthSpec I (Moderation.Msg R N T) T + Credential.ActSpec M SK Req Resp T N Pres

/-- The Moderators' and RPs' state: the moderation state and the credential state. -/
abbrev JState (M R N T Req : Type) := Moderation.ModState R N T × Credential.CredState M Req T N

/-- The monad the honest parties run in. -/
abbrev JM (M R N T I SK Req Resp Pres : Type) :=
  StateT (JState M R N T Req) (OracleComp (JSpec M R N T I SK Req Resp Pres))

/-- Ask the moderation game's MAC oracles from the joint interface. -/
def liftL : QueryImpl (AuthSpec I (Moderation.Msg R N T) T)
    (OracleComp (JSpec M R N T I SK Req Resp Pres)) := fun t =>
  (JSpec M R N T I SK Req Resp Pres).query (Sum.inl t)

/-- Ask the credential game's VOLE-ACT oracles from the joint interface. -/
def liftR : QueryImpl (Credential.ActSpec M SK Req Resp T N Pres)
    (OracleComp (JSpec M R N T I SK Req Resp Pres)) := fun t =>
  (JSpec M R N T I SK Req Resp Pres).query (Sum.inr t)

/-- The adversary's queries. -/
inductive Query (M R N T Req Pres : Type)
  | mod (t : Moderation.Query M R N T)
  | spend (r : R) (n : ℕ) (o : Option R) (sc : T) (nf : N) (pres : Pres) (deferred : Bool)
  | issue (m : M) (req : Req) (st : Credential.CState)
  | honestRequest (m : M)
  | corruptMod (m : M)

/-- Answers. -/
inductive Answer (R N T SK Req Resp : Type)
  | mod (a : Moderation.Answer R N T)
  | cred (a : Credential.Answer SK Req Resp)

/-- The adversary's interface. -/
@[reducible] def Spec (M R N T SK Req Resp Pres : Type) :=
  Query M R N T Req Pres →ₒ Answer R N T SK Req Resp

/-- Whether a moderation query is a raw presentation. -/
def isPresent : Moderation.Query M R N T → Bool
  | .present .. => true
  | _ => false

variable [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]
  [DecidableEq Req]

section Handlers

variable (fx : Moderation.Fixes) (keyOf : R → I) (mk : I → M)

/-- A moderation query, run on the moderation state. -/
def modStep (t : Moderation.Query M R N T) :
    JM M R N T I SK Req Resp Pres (Answer R N T SK Req Resp) := StateT.mk fun s =>
  if isPresent t then pure (.mod .rejected, s)
  else (fun x => (Answer.mod x.1, (x.2, s.2))) <$>
    simulateQ liftL ((Moderation.modImpl fx keyOf mk t).run s.1)

/-- A credential query, run on the credential state. -/
def credStep (t : Credential.Query M Req T N Pres) :
    JM M R N T I SK Req Resp Pres (Answer R N T SK Req Resp) := StateT.mk fun s =>
  (fun x => (Answer.cred x.1, (s.1, x.2))) <$>
    simulateQ (liftR (I := I) (R := R)) ((Credential.credImpl (SK := SK) (Resp := Resp) t).run s.2)

/-- A spend: the credential presentation, then the moderation presentation. -/
def spendStep (r : R) (n : ℕ) (o : Option R) (sc : T) (nf : N) (pres : Pres) (d : Bool) :
    JM M R N T I SK Req Resp Pres (Answer R N T SK Req Resp) := StateT.mk fun s =>
  if (mk (keyOf r), nf) ∈ s.2.used then pure (.mod .rejected, s)
  else do
    let a ← simulateQ (liftR (I := I) (R := R))
      (Credential.aask (SK := SK) (Resp := Resp) (.verify (mk (keyOf r)) sc nf pres))
    match (a : Credential.AAnswer SK Req Resp N) with
    | .verdict true => do
      let x ← simulateQ (liftL (SK := SK) (Req := Req) (Resp := Resp) (Pres := Pres))
        ((Moderation.presentImpl fx keyOf mk r n o sc nf d).run s.1)
      match x.1 with
      | .receipt _ => pure (.mod x.1, (x.2,
          { used := (mk (keyOf r), nf) :: s.2.used
            log := .presAccept (mk (keyOf r)) sc nf :: s.2.log }))
      | _ => pure (.mod x.1, (x.2, s.2))
    | _ => pure (.mod .rejected, s)

/-- The honest parties. -/
def jImpl : QueryImpl (Spec M R N T SK Req Resp Pres) (JM M R N T I SK Req Resp Pres) := fun q =>
  match q with
  | .mod t => modStep fx keyOf mk t
  | .spend r n o sc nf pres d => spendStep fx keyOf mk r n o sc nf pres d
  | .issue m req st => credStep (.issue m req st)
  | .honestRequest m => credStep (.honestRequest m)
  | .corruptMod m => credStep (.corruptMod m)

end Handlers

/-- Both primitives' real oracles, each on its own state. -/
def jointImpl (msch : AuthScheme I K (Moderation.Msg R N T) T) (ks : I → K)
    (asch : Credential.ActScheme M SK Req Resp T N Pres) (sks : M → SK) :
    QueryImpl (JSpec M R N T I SK Req Resp Pres) (StateT (AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N) ProbComp) :=
  QueryImpl.onFst (τ := Credential.AState M Req N) (authImpl msch ks) +
    QueryImpl.onSnd (σ := AuthState I (Moderation.Msg R N T) T) (Credential.actImpl asch sks)

/-- The composed game. -/
def game (msch : AuthScheme I K (Moderation.Msg R N T) T)
    (asch : Credential.ActScheme M SK Req Resp T N Pres) (fx : Moderation.Fixes)
    (keyOf : R → I) (mk : I → M) (A : OracleComp (Spec M R N T SK Req Resp Pres) Unit) :
    ProbComp ((Unit × JState M R N T Req) × AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N) := do
  let ks ← msch.keygen
  let sks ← asch.keygen
  (simulateQ (jointImpl msch ks asch sks)
    ((simulateQ (jImpl fx keyOf mk) A).run (Moderation.ModState.init R N T, ⟨[], []⟩))).run
      (AuthState.init, Credential.AState.init)

/-! ## Running one primitive's oracles inside the joint experiment -/

section Runs

variable (msch : AuthScheme I K (Moderation.Msg R N T) T) (ks : I → K)
  (asch : Credential.ActScheme M SK Req Resp T N Pres) (sks : M → SK)

theorem simulateQ_liftL {α : Type} (oa : OracleComp (AuthSpec I (Moderation.Msg R N T) T) α) :
    simulateQ (jointImpl msch ks asch sks) (simulateQ liftL oa) =
      simulateQ (QueryImpl.onFst (τ := Credential.AState M Req N) (authImpl msch ks)) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by
    simp only [liftL]; rw [simulateQ_spec_query]; rfl) oa

theorem simulateQ_liftR {α : Type} (oa : OracleComp (Credential.ActSpec M SK Req Resp T N Pres) α) :
    simulateQ (jointImpl msch ks asch sks) (simulateQ (liftR (I := I) (R := R)) oa) =
      simulateQ (QueryImpl.onSnd (σ := AuthState I (Moderation.Msg R N T) T)
        (Credential.actImpl asch sks)) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by
    simp only [liftR]; rw [simulateQ_spec_query]; rfl) oa

theorem mem_run_left {α : Type} (oa : OracleComp (AuthSpec I (Moderation.Msg R N T) T) α)
    (a : AuthState I (Moderation.Msg R N T) T) (b : Credential.AState M Req N) (z) :
    z ∈ support ((simulateQ (jointImpl msch ks asch sks)
      (simulateQ (liftL (SK := SK) (Req := Req) (Resp := Resp) (Pres := Pres)) oa)).run (a, b)) ↔
      ∃ y ∈ support ((simulateQ (authImpl msch ks) oa).run a), z = (y.1, (y.2, b)) := by
  rw [simulateQ_liftL, run_onFst]
  simp [eq_comm]

theorem mem_run_right {α : Type} (oa : OracleComp (Credential.ActSpec M SK Req Resp T N Pres) α)
    (a : AuthState I (Moderation.Msg R N T) T) (b : Credential.AState M Req N) (z) :
    z ∈ support ((simulateQ (jointImpl msch ks asch sks)
      (simulateQ (liftR (I := I) (R := R)) oa)).run (a, b)) ↔
      ∃ y ∈ support ((simulateQ (Credential.actImpl asch sks) oa).run b), z = (y.1, (a, y.2)) := by
  rw [simulateQ_liftR, run_onSnd]
  simp [eq_comm]

end Runs

/-! ## The invariant -/

section Invariant

variable (fx : Moderation.Fixes) (keyOf : R → I) (mk : I → M)

/-- The presentations the Moderators accepted in the moderation protocol are exactly those
they recorded as verified VOLE credential presentations. -/
def Link (s : JState M R N T Req) : Prop :=
  (Moderation.presNfs s.1.log).map (fun p => (mk (keyOf p.1), p.2)) =
    Credential.presNfs s.2.log

/-- The composed invariant. -/
structure JInv (s : JState M R N T Req)
    (q : AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N) : Prop where
  mod : Moderation.Inv fx keyOf mk s.1 q.1
  cred : Credential.Inv s.2 q.2
  link : Link keyOf mk s

variable (msch : AuthScheme I K (Moderation.Msg R N T) T) (ks : I → K)
  (asch : Credential.ActScheme M SK Req Resp T N Pres) (sks : M → SK)

theorem jinv_mod (t : Moderation.Query M R N T) (s : JState M R N T Req)
    (q : AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N)
    (h : JInv fx keyOf mk s q) (z)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks asch sks)
      ((modStep (SK := SK) (Resp := Resp) (Pres := Pres) fx keyOf mk t).run s)).run q)) :
    JInv fx keyOf mk z.1.2 z.2 := by
  obtain ⟨s1, s2⟩ := s
  obtain ⟨q1, q2⟩ := q
  by_cases hp : isPresent t = true
  · simp [modStep, hp] at hz; subst hz; exact h
  simp only [modStep, hp, Bool.false_eq_true, ↓reduceIte, StateT.run_mk, simulateQ_map,
    StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨y, hy, rfl⟩ := (mem_run_left msch ks asch sks _ q1 q2 w).mp hw
  have ht : ∀ r n o sc nf d, t ≠ .present r n o sc nf d := by
    rintro r n o sc nf d rfl; simp [isPresent] at hp
  refine ⟨Moderation.inv_step msch ks fx keyOf mk t s1 q1 h.mod y hy, h.cred, ?_⟩
  have := Moderation.presNfs_frame msch ks fx keyOf mk t ht s1 q1 y hy
  simpa [Link, this] using h.link

theorem jinv_cred (t : Credential.Query M Req T N Pres)
    (ht : ∀ m ctx nf pres, t ≠ .present m ctx nf pres) (s : JState M R N T Req)
    (q : AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N)
    (h : JInv fx keyOf mk s q) (z)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks asch sks)
      ((credStep (I := I) (R := R) (SK := SK) (Resp := Resp) t).run s)).run q)) :
    JInv fx keyOf mk z.1.2 z.2 := by
  obtain ⟨s1, s2⟩ := s
  obtain ⟨q1, q2⟩ := q
  simp only [credStep, StateT.run_mk, simulateQ_map, StateT.run_map, support_map,
    Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨y, hy, rfl⟩ := (mem_run_right msch ks asch sks _ q1 q2 w).mp hw
  refine ⟨h.mod, Credential.inv_step asch sks t s2 q2 h.cred y hy, ?_⟩
  have hl := h.link
  simp only [Link] at hl ⊢
  rw [hl]
  cases t with
  | present m ctx nf pres => exact absurd rfl (ht m ctx nf pres)
  | issue m req st =>
    simp [Credential.credImpl, Credential.issueImpl, Credential.aask, Credential.actImpl] at hy
    obtain ⟨r, -, rfl⟩ := hy
    simp
  | honestRequest m =>
    simp [Credential.credImpl, Credential.honestImpl, Credential.aask, Credential.actImpl] at hy
    obtain ⟨r, nf, -, rfl⟩ := hy
    simp
  | corruptMod m =>
    simp [Credential.credImpl, Credential.corruptImpl, Credential.aask, Credential.actImpl] at hy
    subst hy
    simp

theorem jinv_spend (r : R) (n : ℕ) (o : Option R) (sc : T) (nf : N) (pres : Pres) (d : Bool)
    (s : JState M R N T Req)
    (q : AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N)
    (h : JInv fx keyOf mk s q) (z)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks asch sks)
      ((spendStep (SK := SK) (Resp := Resp) fx keyOf mk r n o sc nf pres d).run s)).run q)) :
    JInv fx keyOf mk z.1.2 z.2 := by
  obtain ⟨s1, s2⟩ := s
  obtain ⟨q1, q2⟩ := q
  by_cases hu : (mk (keyOf r), nf) ∈ s2.used
  · simp [spendStep, hu] at hz; subst hz; exact h
  simp only [spendStep, hu, ↓reduceIte, StateT.run_mk, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  obtain ⟨y, hy, rfl⟩ := (mem_run_right msch ks asch sks _ q1 q2 w).mp hw
  simp [Credential.aask, Credential.actImpl] at hy
  subst hy
  have hc := Credential.inv_verify h.cred (mk (keyOf r)) nf (asch.verify (sks (mk (keyOf r))) sc nf pres)
  cases hb : asch.verify (sks (mk (keyOf r))) sc nf pres
  · simp only [hb] at hz hc
    simp at hz
    subst hz
    exact ⟨h.mod, hc, h.link⟩
  simp only [hb] at hz hc
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w2, hw2, hz⟩ := hz
  obtain ⟨y2, hy2, rfl⟩ := (mem_run_left msch ks asch sks _ q1 _ w2).mp hw2
  have hm := Moderation.inv_present msch ks fx keyOf mk r n o sc nf d s1 q1 h.mod y2 hy2
  rcases Moderation.presNfs_present msch ks fx keyOf mk r n o sc nf d s1 q1 y2 hy2 with
    ⟨rc, hrc, hpn⟩ | ⟨hrj, hs⟩
  · simp only [hrc] at hz
    simp at hz
    subst hz
    refine ⟨hm, Credential.inv_record hc _ sc nf hu (by simp [Credential.AState.afterVerify]), ?_⟩
    have hl := h.link
    simp only [Link] at hl ⊢
    rw [hpn]
    simpa using hl
  · simp only [hrj] at hz
    simp at hz
    subst hz
    refine ⟨hm, hc, ?_⟩
    simpa [Link, hs] using h.link

end Invariant


/-! ## Every reachable state satisfies the invariant -/

section Theorems

variable (msch : AuthScheme I K (Moderation.Msg R N T) T)
  (asch : Credential.ActScheme M SK Req Resp T N Pres) (fx : Moderation.Fixes) (keyOf : R → I)
  (mk : I → M) (A : OracleComp (Spec M R N T SK Req Resp Pres) Unit)

theorem jinv_step (ks : I → K) (sks : M → SK) (t : Query M R N T Req Pres)
    (s : JState M R N T Req)
    (q : AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N)
    (h : JInv fx keyOf mk s q) (z)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks asch sks)
      ((jImpl fx keyOf mk t).run s)).run q)) :
    JInv fx keyOf mk z.1.2 z.2 := by
  cases t with
  | mod t => exact jinv_mod fx keyOf mk msch ks asch sks t s q h z hz
  | spend r n o sc nf pres d => exact jinv_spend fx keyOf mk msch ks asch sks r n o sc nf pres d s q h z hz
  | issue m req st =>
    exact jinv_cred fx keyOf mk msch ks asch sks (.issue m req st) (by simp) s q h z hz
  | honestRequest m =>
    exact jinv_cred fx keyOf mk msch ks asch sks (.honestRequest m) (by simp) s q h z hz
  | corruptMod m =>
    exact jinv_cred fx keyOf mk msch ks asch sks (.corruptMod m) (by simp) s q h z hz

theorem jinv_init :
    JInv fx keyOf mk ((Moderation.ModState.init R N T, ⟨[], []⟩) : JState M R N T Req)
      ((AuthState.init, Credential.AState.init) :
        AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N) :=
  ⟨Moderation.inv_init fx keyOf mk, Credential.inv_init, by
    simp [Link, Moderation.ModState.init]⟩

/-- Every reachable state of the composed game satisfies the invariant. -/
theorem jinv_reachable (z) (hz : z ∈ support (game msch asch fx keyOf mk A)) :
    JInv fx keyOf mk z.1.2 z.2 := by
  unfold game at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨sks, -, hz⟩ := hz
  exact OracleComp.simulateQ_run_simulateQ_run_preservesInv (jointImpl msch ks asch sks)
    (jImpl fx keyOf mk) (JInv fx keyOf mk)
    (fun t s q h z hz => jinv_step msch asch fx keyOf mk ks sks t s q h z hz) A _ _
    (jinv_init fx keyOf mk) hz

/-! ## The events the bounds are stated in -/

/-- A MAC verification accepted a pair the tag oracle never produced. -/
noncomputable def jForged : ℝ≥0∞ :=
  Pr{let z ← game msch asch fx keyOf mk A}[z.2.1.forged = true]

/-- Two MAC tag queries on different inputs gave the same tag. -/
noncomputable def jCollided : ℝ≥0∞ :=
  Pr{let z ← game msch asch fx keyOf mk A}[z.2.1.collided = true]

/-- VOLE-ACT one-more forgery at an uncorrupted Moderator. -/
noncomputable def jOneMore : ℝ≥0∞ :=
  Pr{let z ← game msch asch fx keyOf mk A}[z.2.2.oneMore = true]

/-- VOLE-ACT honest-nullifier forgery at an uncorrupted Moderator. -/
noncomputable def jHonestForged : ℝ≥0∞ :=
  Pr{let z ← game msch asch fx keyOf mk A}[z.2.2.honestForged = true]

theorem le_flag (P : JState M R N T Req → Prop)
    (flag : AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N → Bool)
    (hP : ∀ s q, JInv fx keyOf mk s q → flag q = false → P s) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ P z.1.2] ≤
      Pr{let z ← game msch asch fx keyOf mk A}[flag z.2 = true] := by
  refine prEvent_mono_of_support (game msch asch fx keyOf mk A) _ _ fun z hz hn => ?_
  by_contra hf
  exact hn (hP _ _ (jinv_reachable msch asch fx keyOf mk A z hz) (by simpa using hf))

/-! ## The properties of the composed protocol -/

/-- S4, end to end: at each Moderator whose credential key did not leak, the presentations it
accepted in the moderation protocol never outnumber the Credentials it issued in the `ok`
state. -/
def S4 (s : JState M R N T Req) : Prop :=
  ∀ m, Credential.countAt ((Moderation.presNfs s.1.log).map fun p => (mk (keyOf p.1), p.2)) m ≤
      Credential.okCount s.2.log m ∨ Credential.Event.corruptModerator m ∈ s.2.log

/-- S6, end to end: if the moderation protocol accepted an honest Client's nullifier, the
Moderator issued that Client's request in the `ok` state, unless its credential key leaked. -/
def S6 (s : JState M R N T Req) : Prop :=
  ∀ r nf sc req, Moderation.Event.presAccept r nf sc ∈ s.1.log →
    Credential.Event.credRequested (mk (keyOf r)) req nf ∈ s.2.log →
      Credential.Event.credIssued (mk (keyOf r)) req .ok ∈ s.2.log ∨
        Credential.Event.corruptModerator (mk (keyOf r)) ∈ s.2.log

theorem S4_of_jinv {s : JState M R N T Req}
    {q : AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N} (h : JInv fx keyOf mk s q) (hq : q.2.oneMore = false) :
    S4 keyOf mk s := by
  intro m
  rw [h.link]
  exact Credential.S4_of_inv h.cred hq m

theorem S6_of_jinv {s : JState M R N T Req}
    {q : AuthState I (Moderation.Msg R N T) T × Credential.AState M Req N} (h : JInv fx keyOf mk s q) (hq : q.2.honestForged = false) :
    S6 keyOf mk s := by
  intro r nf sc req hp hr
  have hm : (r, nf) ∈ Moderation.presNfs s.1.log := Moderation.mem_presNfs.mpr ⟨sc, hp⟩
  have hc : (mk (keyOf r), nf) ∈ Credential.presNfs s.2.log := by
    rw [← h.link]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
  obtain ⟨e, he, hef⟩ := List.mem_filterMap.mp hc
  cases e with
  | presAccept m ctx nf' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hef
    obtain ⟨rfl, rfl⟩ := hef
    exact Credential.S6_of_inv h.cred hq _ req _ ctx hr he
  | _ => simp at hef

/-- S4 in the composed game. -/
theorem S4_game :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ S4 keyOf mk z.1.2] ≤
      jOneMore msch asch fx keyOf mk A :=
  le_flag msch asch fx keyOf mk A _ (fun q => q.2.oneMore) fun _ _ h hq => S4_of_jinv fx keyOf mk h hq

/-- S6 in the composed game. -/
theorem S6_game :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ S6 keyOf mk z.1.2] ≤
      jHonestForged msch asch fx keyOf mk A :=
  le_flag msch asch fx keyOf mk A _ (fun q => q.2.honestForged)
    fun _ _ h hq => S6_of_jinv fx keyOf mk h hq

/-- S5 in the composed game: each Moderator accepts a nullifier at most once, with certainty. -/
theorem S5_game :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S5 keyOf mk z.1.2.1.log] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
    not_not.mpr (Moderation.S5_of_inv (jinv_reachable msch asch fx keyOf mk A z hz).mod)

/-- S7 in the composed game. -/
theorem S7_game :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S7 keyOf z.1.2.1.log] ≤
      jForged msch asch fx keyOf mk A :=
  le_flag msch asch fx keyOf mk A (fun s => Moderation.S7 keyOf s.1.log) (fun q => q.1.forged)
    fun _ _ h hf => Moderation.S7_of_inv h.mod hf

/-- S8 in the composed game, given the spend-nonce fix. -/
theorem S8_game (hfix : fx.spendNonce = true) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S8 z.1.2.1.log] ≤
      jCollided msch asch fx keyOf mk A :=
  le_flag msch asch fx keyOf mk A (fun s => Moderation.S8 s.1.log) (fun q => q.1.collided)
    fun _ _ h hc => Moderation.S8_of_inv h.mod hc hfix

/-- S9 in the composed game, given per-RP keys or the origin fix. -/
theorem S9_game (hfix : Function.Injective keyOf ∨ fx.origin = true) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S9 keyOf z.1.2.1.log] ≤
      jForged msch asch fx keyOf mk A :=
  le_flag msch asch fx keyOf mk A (fun s => Moderation.S9 keyOf s.1.log) (fun q => q.1.forged)
    fun _ _ h hf => Moderation.S9_of_inv h.mod hf hfix

/-- S10b in the composed game. -/
theorem S10b_game :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S10b keyOf mk z.1.2.1.log] ≤
      jForged msch asch fx keyOf mk A :=
  le_flag msch asch fx keyOf mk A (fun s => Moderation.S10b keyOf mk s.1.log) (fun q => q.1.forged)
    fun _ _ h hf => Moderation.S10b_of_inv h.mod hf

/-- S10 in the composed game, given the zero-default and one-update fixes. -/
theorem S10_game (hzero : fx.zeroDefault = true) (hone : fx.oneUpdate = true) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S10 keyOf mk z.1.2.1.log] ≤
      jForged msch asch fx keyOf mk A :=
  le_flag msch asch fx keyOf mk A (fun s => Moderation.S10 keyOf mk s.1.log) (fun q => q.1.forged)
    fun _ _ h hf => Moderation.S10_of_inv h.mod hf hzero hone

/-- S10 in the composed game, given the zero-default and spend-nonce fixes. -/
theorem S10_game_nonce (hzero : fx.zeroDefault = true) (hnonce : fx.spendNonce = true) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S10 keyOf mk z.1.2.1.log] ≤
      jForged msch asch fx keyOf mk A + jCollided msch asch fx keyOf mk A := by
  unfold jForged jCollided
  refine le_trans (prEvent_mono_of_support (game msch asch fx keyOf mk A) _
    (fun z => z.2.1.forged = true ∨ z.2.1.collided = true) fun z hz hn => ?_)
    (prEvent_or_le _ _ _)
  by_contra hfc
  simp only [not_or, Bool.not_eq_true] at hfc
  exact hn (Moderation.S10_of_inv_nonce (jinv_reachable msch asch fx keyOf mk A z hz).mod hfc.1 hfc.2 hzero hnonce)

end Theorems

end MoleGames.Composed
