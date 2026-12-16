import MoleGames.Deps
import MoleGames.Basic

/-!
# Endorsement privacy: P_GRANT, P_CROSS, P_MULTI, and H1

The adversary plays every Anchor and every Moderator (it picks their keys, signatures and
configurations), as in the Tamarin privacy theory. It drives honest Clients through grants and
redemptions and may ask for a challenge: two Clients redeem at the same Moderator, and the
adversary sees the two redemptions in an order that depends on a hidden bit `b`. It wins if it
guesses `b`. One game covers the three Tamarin scenarios, depending on what the adversary does
before the challenge:

* `P_GRANT`: grant both Clients (by different Anchors), then challenge. Linking a redemption to
  its grant, or to its Anchor, decides `b`.
* `P_CROSS`: redeem both at a Moderator `M1`, then challenge at `M2`.
* `P_MULTI`: redeem both at `M` (show 0), then challenge at `M` (show 1).

H1 (the endorsement key never leaves the Client) is the same setting where the adversary
instead outputs a guess for an honest Client's key.

## Assumption

`ihatSimAdv`: VOLE-IHAT is simulatable. The real oracles (honest Clients with real keys) are
indistinguishable from ideal ones in which a grant request is simulated without the key, each
redemption is a fresh nullifier and a proof simulated from the public statement (anchor set,
context, digest), and no key guess is ever right. This bundles the hiding of the grant
commitment, the zero-knowledge of the issuance and redemption proofs, and the pseudorandomness
of the nullifier PRF on inputs `(K, ctx_red, show index)` that an honest Client never repeats.
The drafts don't prove any of these for VOLE-IHAT.

The proof is a hybrid: in the ideal world the challenge's answers don't depend on `b` at all
(`ideal_indep`), so the advantage is at most two simulatability advantages.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Privacy.Endorsement

/-- Abstract VOLE-IHAT with its simulator. `St` is an Anchor set as the Moderator configures
it. -/
structure IhatPrivScheme (APK Sig CK Req St Ctx Dig Nf Prf : Type) where
  /-- An honest Client's key `K` and its grant request (commitment and issuance proof). -/
  clientGen : ProbComp (CK × Req)
  /-- The Client's check of the Anchor's signature on its request. -/
  grantOk : APK → Req → Sig → Bool
  /-- Anchor-set membership. -/
  mem : APK → St → Bool
  /-- A redemption: nullifier `prf(K, ctx_red, i)` and proof, at show index `i`. -/
  prove : CK → Req → APK → Sig → St → Ctx → ℕ → Dig → ProbComp (Nf × Prf)
  /-- Simulated grant request, independent of `K`. -/
  simReq : ProbComp Req
  /-- Simulated redemption: a fresh nullifier and a proof from the public statement. -/
  simProve : St → Ctx → Dig → ProbComp (Nf × Prf)

section Spec

variable (APK Sig CK Req St Ctx Dig Nf Prf : Type)

/-- Queries to the honest Clients' VOLE-IHAT oracles. -/
inductive OQ
  | gen
  | fin (j : ℕ) (apk : APK) (sig : Sig)
  | status (j : ℕ) (S : St) (ctx : Ctx)
  | prove (j : ℕ) (S : St) (ctx : Ctx) (dig : Dig)
  | checkKey (j : ℕ) (g : CK)

/-- Answers of those oracles. -/
inductive OA
  | client (j : ℕ) (req : Req)
  | ok (b : Bool)
  | status (n : Option ℕ)
  | proof (p : Option (Nf × Prf))

/-- The oracle interface. -/
@[reducible] def OSpec := OQ APK Sig CK St Ctx Dig →ₒ OA Req Nf Prf

end Spec

/-- Bump a show counter. -/
def bump {Ctx : Type} [DecidableEq Ctx] (f : ℕ → Ctx → ℕ) (j : ℕ) (ctx : Ctx) : ℕ → Ctx → ℕ :=
  Function.update f j (Function.update (f j) ctx (f j ctx + 1))

theorem bump_ne {Ctx : Type} [DecidableEq Ctx] (f : ℕ → Ctx → ℕ) {j k : ℕ} (ctx : Ctx)
    (h : k ≠ j) : bump f j ctx k = f k := by
  simp [bump, Function.update_of_ne h]

theorem bump_comm {Ctx : Type} [DecidableEq Ctx] (f : ℕ → Ctx → ℕ) {j k : ℕ} (ctx : Ctx)
    (h : j ≠ k) : bump (bump f j ctx) k ctx = bump (bump f k ctx) j ctx := by
  have h1 : bump f j ctx k = f k := bump_ne f ctx h.symm
  have h2 : bump f k ctx j = f j := bump_ne f ctx h
  show Function.update (bump f j ctx) k
      (Function.update (bump f j ctx k) ctx (bump f j ctx k ctx + 1)) =
    Function.update (bump f k ctx) j
      (Function.update (bump f k ctx j) ctx (bump f k ctx j ctx + 1))
  rw [h1, h2]
  unfold bump
  exact Function.update_comm h _ _ _

/-- Real state: each Client's key and request, its endorsement, and its show counters. -/
structure RState (APK Sig CK Req Ctx : Type) where
  clients : List (CK × Req)
  endorsed : ℕ → Option (APK × Sig)
  shows : ℕ → Ctx → ℕ

/-- Ideal state: no keys. -/
structure IState (APK Sig Req Ctx : Type) where
  clients : List Req
  endorsed : ℕ → Option (APK × Sig)
  shows : ℕ → Ctx → ℕ

def RState.init {APK Sig CK Req Ctx : Type} : RState APK Sig CK Req Ctx :=
  ⟨[], fun _ => none, fun _ _ => 0⟩

def IState.init {APK Sig Req Ctx : Type} : IState APK Sig Req Ctx :=
  ⟨[], fun _ => none, fun _ _ => 0⟩

variable {APK Sig CK Req St Ctx Dig Nf Prf : Type} [DecidableEq Ctx] [DecidableEq CK]

/-- Honest Clients with real keys. -/
def realImpl (L : ℕ) (sch : IhatPrivScheme APK Sig CK Req St Ctx Dig Nf Prf) :
    QueryImpl (OSpec APK Sig CK Req St Ctx Dig Nf Prf)
      (StateT (RState APK Sig CK Req Ctx) ProbComp) := fun q =>
  match q with
  | .gen => do
    let s ← get
    let c ← (sch.clientGen : ProbComp (CK × Req))
    set { s with clients := s.clients ++ [c] }
    return .client s.clients.length c.2
  | .fin j apk sig => do
    let s ← get
    match s.clients[j]? with
    | some c =>
      if sch.grantOk apk c.2 sig then do
        set { s with endorsed := Function.update s.endorsed j (some (apk, sig)) }
        return .ok true
      else return .ok false
    | none => return .ok false
  | .status j S ctx => do
    let s ← get
    match s.clients[j]?, s.endorsed j with
    | some _, some e => return .status (if sch.mem e.1 S then some (s.shows j ctx) else none)
    | _, _ => return .status none
  | .prove j S ctx dig => do
    let s ← get
    match s.clients[j]?, s.endorsed j with
    | some c, some e =>
      if sch.mem e.1 S ∧ s.shows j ctx < L then do
        let p ← (sch.prove c.1 c.2 e.1 e.2 S ctx (s.shows j ctx) dig : ProbComp (Nf × Prf))
        set { s with shows := bump s.shows j ctx }
        return .proof (some p)
      else return .proof none
    | _, _ => return .proof none
  | .checkKey j g => do
    let s ← get
    return .ok (decide ((s.clients[j]?).map Prod.fst = some g))

/-- What the ideal Clients' `status` oracle reveals: the show count of Client `j` at context
`ctx`, if it is endorsed under an Anchor in `S`. -/
def IState.stat (sch : IhatPrivScheme APK Sig CK Req St Ctx Dig Nf Prf)
    (s : IState APK Sig Req Ctx) (j : ℕ) (S : St) (ctx : Ctx) : Option ℕ :=
  match s.clients[j]?, s.endorsed j with
  | some _, some e => if sch.mem e.1 S then some (s.shows j ctx) else none
  | _, _ => none

/-- Ideal Clients: simulated requests and redemptions, and key guesses never succeed. -/
def idealImpl (L : ℕ) (sch : IhatPrivScheme APK Sig CK Req St Ctx Dig Nf Prf) :
    QueryImpl (OSpec APK Sig CK Req St Ctx Dig Nf Prf)
      (StateT (IState APK Sig Req Ctx) ProbComp) := fun q =>
  match q with
  | .gen => do
    let s ← get
    let r ← (sch.simReq : ProbComp Req)
    set { s with clients := s.clients ++ [r] }
    return .client s.clients.length r
  | .fin j apk sig => do
    let s ← get
    match s.clients[j]? with
    | some r =>
      if sch.grantOk apk r sig then do
        set { s with endorsed := Function.update s.endorsed j (some (apk, sig)) }
        return .ok true
      else return .ok false
    | none => return .ok false
  | .status j S ctx => do
    let s ← get
    return .status (s.stat sch j S ctx)
  | .prove j S ctx dig => do
    let s ← get
    match s.stat sch j S ctx with
    | some n =>
      if n < L then do
        let p ← (sch.simProve S ctx dig : ProbComp (Nf × Prf))
        set { s with shows := bump s.shows j ctx }
        return .proof (some p)
      else return .proof none
    | none => return .proof none
  | .checkKey _ _ => return .ok false

/-- Run against the real oracles. -/
def realExp (L : ℕ) (sch : IhatPrivScheme APK Sig CK Req St Ctx Dig Nf Prf) {α : Type}
    (B : OracleComp (OSpec APK Sig CK Req St Ctx Dig Nf Prf) α) :
    ProbComp (α × RState APK Sig CK Req Ctx) :=
  (simulateQ (realImpl L sch) B).run RState.init

/-- Run against the ideal oracles. -/
def idealExp (L : ℕ) (sch : IhatPrivScheme APK Sig CK Req St Ctx Dig Nf Prf) {α : Type}
    (B : OracleComp (OSpec APK Sig CK Req St Ctx Dig Nf Prf) α) :
    ProbComp (α × IState APK Sig Req Ctx) :=
  (simulateQ (idealImpl L sch) B).run IState.init

/-- VOLE-IHAT simulatability advantage of a distinguisher `B` (named assumption). -/
noncomputable def ihatSimAdv (L : ℕ) (sch : IhatPrivScheme APK Sig CK Req St Ctx Dig Nf Prf)
    (B : OracleComp (OSpec APK Sig CK Req St Ctx Dig Nf Prf) Bool) : ℝ :=
  |(Pr{let z ← realExp L sch B}[z.1 = true]).toReal -
    (Pr{let z ← idealExp L sch B}[z.1 = true]).toReal|

/-! ## The protocol privacy game -/

section Game

variable (APK Sig Req St Mod Breq Nf Prf : Type)

/-- The privacy adversary's queries: create a Client (it asks the adversary's Anchor for a
grant), hand it the Anchor's signature, have it redeem at a Moderator with a configured
Anchor set and an issuance request, or ask for a challenge. -/
inductive Query
  | newClient
  | finalize (j : ℕ) (apk : APK) (sig : Sig)
  | redeem (j : ℕ) (m : Mod) (S : St) (breq : Breq)
  | challenge (j0 j1 : ℕ) (m : Mod) (S : St) (breq1 breq2 : Breq)

/-- Answers: what the Anchor and Moderator see. -/
inductive Answer
  | client (j : ℕ) (req : Req)
  | ok (b : Bool)
  | redemption (p : Option (Nf × Prf))
  | pair (p1 p2 : Option (Nf × Prf))
  | rejected

/-- The privacy adversary's interface. -/
@[reducible] def Spec := Query APK Sig St Mod Breq →ₒ Answer Req Nf Prf

end Game

variable {Mod Breq : Type}

/-- Ask the Clients' oracles. -/
def oq (q : OQ APK Sig CK St Ctx Dig) :
    OracleComp (OSpec APK Sig CK Req St Ctx Dig Nf Prf) (OA Req Nf Prf) :=
  (OSpec APK Sig CK Req St Ctx Dig Nf Prf).query q

/-- The honest Clients in world `b`. `ctxRed m` is the redemption context for Moderator `m`
(`H("MOLE-VOLE-IHAT-ctx_red-v1" ‖ origin)`) and `digest m breq` the challenge digest. The
challenge needs both Clients endorsed under an Anchor in `S` and at the same show count, so
that both can redeem; then world `b` outputs Client `j_b`'s redemption first. -/
def privImpl (L : ℕ) (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig) (b : Bool) :
    QueryImpl (Spec APK Sig Req St Mod Breq Nf Prf)
      (OracleComp (OSpec APK Sig CK Req St Ctx Dig Nf Prf)) := fun q =>
  match q with
  | .newClient => do
    let a ← oq (CK := CK) (Nf := Nf) (Prf := Prf) (Dig := Dig) (St := St) (Ctx := Ctx) .gen
    match a with
    | .client j r => return .client j r
    | _ => return .rejected
  | .finalize j apk sig => do
    let a ← oq (CK := CK) (Nf := Nf) (Prf := Prf) (Dig := Dig) (St := St) (Ctx := Ctx)
      (.fin j apk sig)
    match a with
    | .ok r => return .ok r
    | _ => return .rejected
  | .redeem j m S breq => do
    let a ← oq (CK := CK) (Req := Req) (APK := APK) (Sig := Sig) (.prove j S (ctxRed m) (digest m breq))
    match a with
    | .proof p => return .redemption p
    | _ => return .rejected
  | .challenge j0 j1 m S br1 br2 =>
    if j0 = j1 then return .rejected
    else do
      let a0 ← oq (CK := CK) (Req := Req) (APK := APK) (Sig := Sig) (Nf := Nf) (Prf := Prf)
        (Dig := Dig) (.status j0 S (ctxRed m))
      let a1 ← oq (CK := CK) (Req := Req) (APK := APK) (Sig := Sig) (Nf := Nf) (Prf := Prf)
        (Dig := Dig) (.status j1 S (ctxRed m))
      match a0, a1 with
      | .status (some n0), .status (some n1) =>
        if n0 = n1 ∧ n0 < L then do
          let o1 ← oq (CK := CK) (Req := Req) (APK := APK) (Sig := Sig)
            (.prove (if b then j1 else j0) S (ctxRed m) (digest m br1))
          let o2 ← oq (CK := CK) (Req := Req) (APK := APK) (Sig := Sig)
            (.prove (if b then j0 else j1) S (ctxRed m) (digest m br2))
          match o1, o2 with
          | .proof p1, .proof p2 => return .pair p1 p2
          | _, _ => return .rejected
        else return .rejected
      | _, _ => return .rejected

/-! ## The ideal world does not depend on `b` -/

section Indep

variable (L : ℕ) (sch : IhatPrivScheme APK Sig CK Req St Ctx Dig Nf Prf)

theorem IState.stat_bump (s : IState APK Sig Req Ctx) {j k : ℕ} (S : St) (ctx : Ctx)
    (h : k ≠ j) :
    IState.stat sch { s with shows := bump s.shows j ctx } k S ctx = IState.stat sch s k S ctx := by
  simp only [IState.stat, bump_ne _ _ h]

theorem run_status_ideal (s : IState APK Sig Req Ctx) (j : ℕ) (S : St) (ctx : Ctx) :
    (simulateQ (idealImpl L sch)
      (oq (CK := CK) (Nf := Nf) (Prf := Prf) (Dig := Dig) (.status j S ctx))).run s =
      pure (.status (s.stat sch j S ctx), s) := by
  simp [oq, idealImpl]

theorem run_prove_ideal (s : IState APK Sig Req Ctx) (j : ℕ) (S : St) (ctx : Ctx) (dig : Dig)
    {n : ℕ} (h : s.stat sch j S ctx = some n) (hn : n < L) :
    (simulateQ (idealImpl L sch)
      (oq (CK := CK) (APK := APK) (Sig := Sig) (Req := Req) (.prove j S ctx dig))).run s =
      (fun p => (OA.proof (Req := Req) (some p), { s with shows := bump s.shows j ctx })) <$>
        sch.simProve S ctx dig := by
  simp [oq, idealImpl, h, hn]

variable (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig)

theorem ideal_compose_indep :
    (idealImpl L sch ∘ₛ privImpl (CK := CK) L ctxRed digest false) =
      (idealImpl L sch ∘ₛ privImpl (CK := CK) L ctxRed digest true) := by
  funext q
  cases q with
  | newClient => rfl
  | finalize => rfl
  | redeem => rfl
  | challenge j0 j1 m S br1 br2 =>
    simp only [QueryImpl.apply_compose, privImpl]
    by_cases hj : j0 = j1
    · simp only [hj, ↓reduceIte]
    simp only [hj, ↓reduceIte, Bool.false_eq_true]
    apply StateT.ext
    intro s
    simp only [simulateQ_bind, StateT.run_bind, run_status_ideal, pure_bind]
    rcases h0 : IState.stat sch s j0 S (ctxRed m) with _ | n0
    · rfl
    rcases h1 : IState.stat sch s j1 S (ctxRed m) with _ | n1
    · rfl
    by_cases hc : n0 = n1 ∧ n0 < L
    swap
    · simp only [hc, ↓reduceIte]
    obtain ⟨rfl, hn⟩ := hc
    have h1' : IState.stat sch { s with shows := bump s.shows j0 (ctxRed m) } j1 S (ctxRed m) =
        some n0 := by rw [IState.stat_bump sch s S _ (Ne.symm hj), h1]
    have h0' : IState.stat sch { s with shows := bump s.shows j1 (ctxRed m) } j0 S (ctxRed m) =
        some n0 := by rw [IState.stat_bump sch s S _ hj, h0]
    simp only [and_self, hn, ↓reduceIte, simulateQ_bind, StateT.run_bind,
      run_prove_ideal L sch s _ _ _ _ h0 hn, run_prove_ideal L sch s _ _ _ _ h1 hn,
      bind_map_left]
    rw [run_prove_ideal L sch _ _ _ _ _ h1' hn, run_prove_ideal L sch _ _ _ _ _ h0' hn]
    simp only [bind_map_left, simulateQ_pure, StateT.run_pure]
    rw [bump_comm s.shows _ hj]
theorem idealExp_indep {α : Type}
    (A : OracleComp (Spec APK Sig Req St Mod Breq Nf Prf) α) :
    idealExp L sch (simulateQ (privImpl (CK := CK) L ctxRed digest false) A) =
      idealExp L sch (simulateQ (privImpl (CK := CK) L ctxRed digest true) A) := by
  unfold idealExp
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    ideal_compose_indep L sch ctxRed digest]

end Indep

/-! ## Theorems -/

theorem tri (a b c : ℝ) : |a - b| ≤ |a - c| + |b - c| := by
  rw [abs_sub_comm b c]; exact abs_sub_le a c b

section Theorems

variable (L : ℕ) (sch : IhatPrivScheme APK Sig CK Req St Ctx Dig Nf Prf)
  (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig)
  (A : OracleComp (Spec APK Sig Req St Mod Breq Nf Prf) Bool)

/-- The privacy game in world `b`: the adversary (all Anchors and Moderators) runs against
honest Clients and outputs a guess. -/
def privExp (b : Bool) : ProbComp (Bool × RState APK Sig CK Req Ctx) :=
  realExp L sch (simulateQ (privImpl (CK := CK) L ctxRed digest b) A)

/-- The adversary's advantage in telling the two worlds apart. -/
noncomputable def privAdv : ℝ :=
  |(Pr{let z ← privExp L sch ctxRed digest A false}[z.1 = true]).toReal -
    (Pr{let z ← privExp L sch ctxRed digest A true}[z.1 = true]).toReal|

/-- **Redemption unlinkability** (Tamarin `P_GRANT`, `P_CROSS` and `P_MULTI`): no adversary
playing every Anchor and Moderator can tell which of two Clients made a redemption, beyond the
VOLE-IHAT simulation advantage of the two distinguishers it yields. -/
theorem unlinkability :
    privAdv L sch ctxRed digest A ≤
      ihatSimAdv L sch (simulateQ (privImpl (CK := CK) L ctxRed digest false) A) +
        ihatSimAdv L sch (simulateQ (privImpl (CK := CK) L ctxRed digest true) A) := by
  unfold privAdv privExp ihatSimAdv
  rw [idealExp_indep L sch ctxRed digest A]
  exact tri _ _ _

/-- The H1 adversary: it plays every Anchor and Moderator against honest Clients and then
names a Client `j` and a guess `g` for its endorsement key. -/
def h1Dist (A : OracleComp (Spec APK Sig Req St Mod Breq Nf Prf) (ℕ × CK)) :
    OracleComp (OSpec APK Sig CK Req St Ctx Dig Nf Prf) Bool := do
  let jg ← simulateQ (privImpl (CK := CK) L ctxRed digest false) A
  let a ← oq (Req := Req) (APK := APK) (Sig := Sig) (Nf := Nf) (Prf := Prf) (St := St) (Ctx := Ctx)
    (Dig := Dig) (.checkKey jg.1 jg.2)
  match a with
  | .ok r => return r
  | _ => return false

/-- The H1 game: the adversary wins if its guess is Client `j`'s key `K`. -/
def h1Exp (A : OracleComp (Spec APK Sig Req St Mod Breq Nf Prf) (ℕ × CK)) :
    ProbComp (Bool × RState APK Sig CK Req Ctx) :=
  realExp L sch (h1Dist L ctxRed digest A)

theorem idealExp_h1 (A : OracleComp (Spec APK Sig Req St Mod Breq Nf Prf) (ℕ × CK)) :
    Pr{let z ← idealExp L sch (h1Dist L ctxRed digest A)}[z.1 = true] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
  simp only [idealExp, h1Dist, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨x, -, y, hy, hz⟩ := hz
  simp [oq, idealImpl] at hy
  subst hy
  simp at hz
  simp [hz]

/-- **H1** (Tamarin `H1_endorsement_key_secret`): an adversary playing every Anchor and
Moderator recovers an honest Client's endorsement key with probability at most the VOLE-IHAT
simulation advantage. -/
theorem H1_game (A : OracleComp (Spec APK Sig Req St Mod Breq Nf Prf) (ℕ × CK)) :
    (Pr{let z ← h1Exp L sch ctxRed digest A}[z.1 = true]).toReal ≤
      ihatSimAdv L sch (h1Dist L ctxRed digest A) := by
  unfold ihatSimAdv h1Exp
  rw [idealExp_h1 L sch ctxRed digest A, ENNReal.toReal_zero, sub_zero]
  exact le_abs_self _

end Theorems

end MoleGames.Privacy.Endorsement
