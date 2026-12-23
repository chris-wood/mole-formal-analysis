import MoleGames.AuthAdv

/-!
# Deployments: running a byte-level scheme on encoded messages

A deployment does not MAC, sign or store typed messages. It turns each typed message into bytes
(an encoding) and, possibly, picks a key by role. `AuthScheme.comap base enc` is the typed
authenticator that a byte-level scheme `base` gives under the map `enc`, which sends an index
and a typed message to the base scheme's index and bytes. Per-role keys are a map that puts the
role into the index; per-role labels put it into the bytes.

Two facts about `comap`, for any base scheme (MAC, signature or lookup):

* `ufAdv_comap`, `collAdv_comap`: if `enc` is injective, the typed scheme is exactly as secure
  as the base scheme. Any adversary against the typed scheme is an adversary against the base
  scheme (`translate`), and the two forgery and collision probabilities are equal. So role
  separation, binding to contents and unforgeability within a role all reduce to the base
  scheme's own unforgeability (`ufAdv` of the base scheme with the identity encoding, which is
  UF-CMVA for a MAC and SUF-CMA for a signature scheme).
* `roleAdv_comap_eq_one`: if `enc` sends two messages of different roles, under one index, to
  the same base index and bytes, and the base scheme is correct, then a two-query adversary
  breaks role separation with probability 1, without breaking the base scheme at all.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames

variable {I I' K M B T : Type} [DecidableEq I] [DecidableEq I'] [DecidableEq M]
  [DecidableEq B] [DecidableEq T]

/-- Map an issued record through the encoding. -/
def encRec (enc : I × M → I' × B) (e : I × M × T) : I' × B × T :=
  ((enc (e.1, e.2.1)).1, (enc (e.1, e.2.1)).2, e.2.2)

/-- The typed authenticator that `base` gives when every message is encoded with `enc`. Every
index sees the base scheme's whole key map. -/
def AuthScheme.comap (base : AuthScheme I' K B T) (enc : I × M → I' × B) :
    AuthScheme I (I' → K) M T where
  keygen := (fun k _ => k) <$> base.keygen
  issue ks recs i m := base.issue (ks i) (recs.map (encRec enc)) (enc (i, m)).1 (enc (i, m)).2
  verify ks recs i m t :=
    base.verify (ks i) (recs.map (encRec enc)) (enc (i, m)).1 (enc (i, m)).2 t

/-- The adversary against the base scheme that runs a typed adversary, encoding each query. -/
def translate (enc : I × M → I' × B) : QueryImpl (AuthSpec I M T) (OracleComp (AuthSpec I' B T)) :=
  (fun im => (tagQ (enc im).1 (enc im).2 : OracleComp (AuthSpec I' B T) T) :
      QueryImpl ((I × M) →ₒ T) (OracleComp (AuthSpec I' B T))) +
    (fun q => (verQ (enc (q.1, q.2.1)).1 (enc (q.1, q.2.1)).2 q.2.2 :
        OracleComp (AuthSpec I' B T) Bool) :
      QueryImpl ((I × M × T) →ₒ Bool) (OracleComp (AuthSpec I' B T)))

/-- The game state the base scheme sees: every record and forgery encoded. -/
def encState (enc : I × M → I' × B) (q : AuthState I M T) : AuthState I' B T where
  tagged := q.tagged.map (encRec enc)
  forgeries := q.forgeries.map fun f => (encRec enc f.1, f.2.map enc)
  collided := q.collided

@[simp] theorem encState_forged (enc : I × M → I' × B) (q : AuthState I M T) :
    (encState enc q).forged = q.forged := by
  simp [encState, AuthState.forged]

@[simp] theorem encState_collided (enc : I × M → I' × B) (q : AuthState I M T) :
    (encState enc q).collided = q.collided := rfl

@[simp] theorem encState_init (enc : I × M → I' × B) :
    encState enc (AuthState.init : AuthState I M T) = AuthState.init := rfl

section inj

variable {enc : I × M → I' × B} (henc : Function.Injective enc)
include henc

theorem encRec_inj : Function.Injective (encRec (T := T) enc) := by
  rintro ⟨i, m, t⟩ ⟨i', m', t'⟩ h
  simp only [encRec, Prod.mk.injEq] at h
  have : enc (i, m) = enc (i', m') := Prod.ext h.1 h.2.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (henc this)
  rw [h.2.2]

theorem encState_afterTag (q : AuthState I M T) (i : I) (m : M) (t : T) :
    encState enc (q.afterTag i m t) =
      (encState enc q).afterTag (enc (i, m)).1 (enc (i, m)).2 t := by
  have key : (∃ e ∈ q.tagged, e.2.2 = t ∧ (e.1 ≠ i ∨ e.2.1 ≠ m)) ↔
      (∃ e ∈ q.tagged.map (encRec enc), e.2.2 = t ∧
        (e.1 ≠ (enc (i, m)).1 ∨ e.2.1 ≠ (enc (i, m)).2)) := by
    constructor
    · rintro ⟨e, he, het, hne⟩
      refine ⟨encRec enc e, List.mem_map_of_mem he, het, ?_⟩
      by_contra hc
      simp only [not_or, not_not, encRec] at hc
      have : enc (e.1, e.2.1) = enc (i, m) := Prod.ext hc.1 hc.2
      obtain ⟨h1, h2⟩ := Prod.mk.inj (henc this)
      rcases hne with hne | hne
      · exact hne h1
      · exact hne h2
    · rintro ⟨_, he, het, hne⟩
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      refine ⟨e, he', het, ?_⟩
      by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨h1, h2⟩ := hc
      rcases e with ⟨ei, em, et⟩
      simp only at h1 h2
      subst h1; subst h2
      simp [encRec] at hne
  simp only [encState, AuthState.afterTag, List.map_cons, AuthState.mk.injEq, true_and]
  refine ⟨rfl, ?_⟩
  congr 1
  exact decide_eq_decide.mpr key

theorem priorIssue_map (l : List (I × M × T)) (t : T) :
    priorIssue (l.map (encRec enc)) t = (priorIssue l t).map enc := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e.2.2 = t
    · simp [priorIssue, List.find?_cons, encRec, h]
    · have h' : (encRec enc e).2.2 ≠ t := h
      simp only [priorIssue, List.map_cons, List.find?_cons, h', h, decide_false] at ih ⊢
      exact ih

theorem encState_afterVerify (q : AuthState I M T) (i : I) (m : M) (t : T) (b : Bool) :
    encState enc (q.afterVerify i m t b) =
      (encState enc q).afterVerify (enc (i, m)).1 (enc (i, m)).2 t b := by
  have hmem : ((enc (i, m)).1, (enc (i, m)).2, t) ∈ q.tagged.map (encRec enc) ↔
      (i, m, t) ∈ q.tagged := by
    rw [show ((enc (i, m)).1, (enc (i, m)).2, t) = encRec enc (i, m, t) from rfl]
    exact List.mem_map_of_injective (encRec_inj henc)
  simp only [encState, AuthState.afterVerify, AuthState.mk.injEq, true_and, and_true]
  by_cases hb : b = true
  · subst hb
    by_cases hm : (i, m, t) ∈ q.tagged
    · simp [hm, hmem]
    · simp [hm, hmem, priorIssue_map henc, encRec]
  · simp at hb; subst hb; simp

/-- Each query of the typed game is the encoded query of the base game, with the state
encoded. -/
theorem comap_query_map_eq (base : AuthScheme I' K B T) (k : I' → K)
    (t : (AuthSpec I M T).Domain) (s : AuthState I M T) :
    Prod.map id (encState enc) <$> (authImpl (base.comap enc) (fun _ => k) t).run s =
      ((authImpl base k ∘ₛ translate enc) t).run (encState enc s) := by
  rcases t with ⟨i, m⟩ | ⟨i, m, t⟩
  · have h1 : (authImpl (base.comap enc) (fun _ => k) (Sum.inl (i, m))).run s =
        (simulateQ (authImpl (base.comap enc) (fun _ => k)) (tagQ i m)).run s := by
      simp [tagQ]
    have h2 : ((authImpl base k ∘ₛ translate enc) (Sum.inl (i, m))).run (encState enc s) =
        (simulateQ (authImpl base k) (tagQ (enc (i, m)).1 (enc (i, m)).2)).run
          (encState enc s) := by
      simp [translate]
    rw [h1, h2, run_tagQ, run_tagQ, Functor.map_map]
    simp only [Prod.map, id, encState_afterTag henc]
    rfl
  · have h1 : (authImpl (base.comap enc) (fun _ => k) (Sum.inr (i, m, t))).run s =
        (simulateQ (authImpl (base.comap enc) (fun _ => k)) (verQ i m t)).run s := by
      simp [verQ]
    have h2 : ((authImpl base k ∘ₛ translate enc) (Sum.inr (i, m, t))).run (encState enc s) =
        (simulateQ (authImpl base k) (verQ (enc (i, m)).1 (enc (i, m)).2 t)).run
          (encState enc s) := by
      simp [translate]
    rw [h1, h2, run_verQ, run_verQ]
    simp only [map_pure, Prod.map, id]
    rw [encState_afterVerify henc]
    rfl

/-- The typed game, with its final state encoded, is the base game against the translated
adversary. -/
theorem map_authExp_comap (base : AuthScheme I' K B T) {α : Type}
    (A : OracleComp (AuthSpec I M T) α) :
    Prod.map id (encState enc) <$> authExp (base.comap enc) A =
      authExp base (simulateQ (translate enc) A) := by
  unfold authExp
  simp only [AuthScheme.comap, bind_map_left, map_bind]
  refine bind_congr fun k => ?_
  have := map_run_simulateQ_eq_of_query_map_eq (authImpl (base.comap enc) fun _ => k)
    (authImpl base k ∘ₛ translate enc) (encState enc)
    (fun t s => comap_query_map_eq henc base k t s) A AuthState.init
  rw [QueryImpl.simulateQ_compose, encState_init] at this
  exact this

/-- Injective encoding: forging against the typed scheme is forging against the base scheme. -/
theorem ufAdv_comap (base : AuthScheme I' K B T) {α : Type}
    (A : OracleComp (AuthSpec I M T) α) :
    ufAdv (base.comap enc) A = ufAdv base (simulateQ (translate enc) A) := by
  unfold ufAdv
  rw [← map_authExp_comap henc, prEvent_map]
  simp [Function.comp_def]

/-- Injective encoding: collisions against the typed scheme are collisions of the base scheme. -/
theorem collAdv_comap (base : AuthScheme I' K B T) {α : Type}
    (A : OracleComp (AuthSpec I M T) α) :
    collAdv (base.comap enc) A = collAdv base (simulateQ (translate enc) A) := by
  unfold collAdv
  rw [← map_authExp_comap henc, prEvent_map]
  simp [Function.comp_def]

end inj

/-! ## A non-separating encoding -/

/-- A base scheme is correct when a value it just issued verifies. -/
def AuthScheme.Correct (base : AuthScheme I' K B T) : Prop :=
  ∀ k ∈ support base.keygen, ∀ recs i b t, t ∈ support (base.issue k recs i b) →
    base.verify k ((i, b, t) :: recs) i b t = true

/-- The two-query role-confusion adversary: get a value for `m1`, present it for `m2`. -/
def confuse (i : I) (m1 m2 : M) : OracleComp (AuthSpec I M T) Unit := do
  let t ← tagQ i m1
  let _ ← verQ i m2 t
  pure ()

/-- If the encoding maps two messages of different roles under index `i` to the same base index
and bytes, role separation fails with probability 1 against any correct base scheme. -/
theorem roleAdv_comap_eq_one {ρ : Type} (role : M → ρ) (base : AuthScheme I' K B T)
    (hcorr : base.Correct) (enc : I × M → I' × B) (i : I) (m1 m2 : M)
    (hrole : role m1 ≠ role m2) (hcoll : enc (i, m1) = enc (i, m2)) :
    roleAdv role (base.comap enc) (confuse (T := T) i m1 m2) = 1 := by
  unfold roleAdv
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  have hne : m1 ≠ m2 := fun h => hrole (h ▸ rfl)
  unfold authExp at hz
  simp only [AuthScheme.comap, bind_map_left, mem_support_bind_iff] at hz
  obtain ⟨k, hk, hz⟩ := hz
  simp only [confuse, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    mem_support_run_tagQ, run_verQ] at hz
  obtain ⟨⟨t, q1⟩, ⟨t', ht', heq⟩, hz⟩ := hz
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  simp only [support_pure, Set.mem_singleton_iff, simulateQ_pure, StateT.run_pure,
    mem_support_bind_iff] at hz
  obtain ⟨_, rfl, hz⟩ := hz
  subst hz
  have hv : base.verify k
      (List.map (encRec enc) ((AuthState.init : AuthState I M T).afterTag i m1 t).tagged)
      (enc (i, m2)).1 (enc (i, m2)).2 t = true := by
    rw [← hcoll]
    simpa [AuthState.init, encRec] using
      hcorr k hk [] (enc (i, m1)).1 (enc (i, m1)).2 t (by simpa [AuthState.init] using ht')
  refine ⟨((i, m2, t), some (i, m1)), ?_, ⟨(i, m1), rfl, hrole⟩⟩
  simp only [AuthState.afterVerify, AuthState.afterTag, AuthState.init, AuthScheme.comap]
  have hv' : base.verify k [encRec enc (i, m1, t)] (enc (i, m2)).1 (enc (i, m2)).2 t = true := by
    simpa [AuthState.init, AuthState.afterTag] using hv
  have hm : (i, m2, t) ∉ [(i, m1, t)] := by simp [Ne.symm hne]
  simp [hv', hm, priorIssue]

end MoleGames
