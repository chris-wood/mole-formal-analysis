import MoleGames.Requester.Binding

/-!
# What goes wrong without each requirement

**The evidence must cover the body** (`swap_game`). Suppose the same evidence serves for any body:
a DPoP proof or a signature over header components alone, or a bearer token, which serves for any
request at all. An attacker keeps an honest requester's evidence and swaps in a receipt of its
own:

1. requester `j` gets a challenge, pays, and authenticates its receipt POST;
2. the attacker gets a challenge for `j` (by replaying one of `j`'s requests) and pays for it with
   its own credential;
3. it posts its own body with `j`'s evidence.

The RP accepts: the commitment matches `j`, the spend context and receipt are genuine, and the
evidence passes. So `Vouched` fails: the RP records that `j` presented a payment `j` never
presented. `Bound` still holds, as `binding_std` says it must: the attacker's receipt was issued
for `j`.

**The RP must tell requesters apart** (`resign_game`). Suppose the commitment is the same for `j`
and for a requester `e` that the attacker can authenticate as, and the RP doesn't keep the
requester itself. That is the case when the RP doesn't bind at all (`H` constant), and when two
credentials have the same identifier: a key id that its signer picks freely, or identifiers of
two mechanisms with no label to tell them apart. The attacker takes `j`'s paid receipt and posts
it as `e`, and `Bound` fails.

Stated for deterministic authenticators (`AuthScheme.ofMac`: the draft's HMAC, a deterministic
signature scheme such as Ed25519 whose verification accepts the signer's output, and bearer
tokens), so that every run is the one described.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Requester

variable {J E S C Hdr M T Ev K SK : Type}
  [DecidableEq J] [DecidableEq E] [DecidableEq C] [DecidableEq Hdr] [DecidableEq M]
  [DecidableEq T] [DecidableEq Ev]

/-- Ask the honest parties one query. -/
def ask (q : Query J E C Hdr T Ev) : OracleComp (Spec J E C Hdr T Ev) (Answer C T Ev) :=
  (Spec J E C Hdr T Ev).query q

/-- The body-swap attacker against honest requester `j`. -/
def swapAttacker (j : J) (h : Hdr) : OracleComp (Spec J E C Hdr T Ev) Unit := do
  let a1 ← ask (.challenge (.inl j))
  match a1 with
  | .challenge n1 c1 sc1 => do
    let r1 ← ask (.moderate n1 c1 sc1)
    match r1 with
    | .receipt (some rc1) => do
      let s1 ← ask (.authn j h ⟨n1, sc1, rc1⟩)
      match s1 with
      | .evidence σ => do
        let a2 ← ask (.challenge (.inl j))
        match a2 with
        | .challenge n2 c2 sc2 => do
          let r2 ← ask (.moderate n2 c2 sc2)
          match r2 with
          | .receipt (some rc2) => do
            let _ ← ask (.post (.inl j) h ⟨n2, sc2, rc2⟩ σ)
            pure ()
          | _ => pure ()
        | _ => pure ()
      | _ => pure ()
    | _ => pure ()
  | _ => pure ()

variable (kg : ProbComp (Unit → K)) (f : K → WMsg C T → T)
  (kgR : ProbComp (J → SK)) (g : SK → M → Ev)
  (H : S → J ⊕ E → C) (keep : Bool) (cover : Hdr → Body T → M)

/-- Every run of the body-swap attack breaks `Vouched`, if evidence is the same for all bodies. -/
theorem swap_breaks_vouched (h : Hdr) (hsame : ∀ k b b', g k (cover h b) = g k (cover h b'))
    (ks : Unit → K) (cks : J → SK) (rs : ℕ → S) (j : J)
    (z : (Unit × WState J E S Hdr T) × AState C T × RState J M Ev)
    (hz : z ∈ support ((simulateQ (jointImpl (AuthScheme.ofMac kg f) ks (AuthScheme.ofMac kgR g) cks)
      (inner H rs keep cover (swapAttacker (E := E) j h))).run (AuthState.init, AuthState.init))) :
    ¬ Vouched z.1.2 := by
  have hsameF : ∀ k b, g k (cover h b) = g k (cover h ⟨0, f (ks ()) (.receipt (f (ks ()) (.spend 0 (H (rs 0) (.inl j))))), f (ks ()) (.receipt (f (ks ()) (.spend 0 (H (rs 0) (.inl j)))))⟩) :=
    fun k b => hsame k b _
  simp [inner, swapAttacker, ask, wImpl, run_challenge, run_moderate, run_authn, run_post,
    postOut, mechCheck, mechAfter, accState, WState.init, hsameF] at hz
  subst_hz
  simp [Vouched]

/-- If evidence is the same for all bodies, the body-swap attacker gets the RP to accept, for an
honest requester, a receipt that the requester never presented, with probability 1. It doesn't
matter whether the RP keeps the requester. -/
theorem swap_game (h : Hdr) (hsame : ∀ k b b', g k (cover h b) = g k (cover h b'))
    (saltGen : ProbComp (ℕ → S)) (j : J) :
    Pr{let z ← game (AuthScheme.ofMac kg f) (AuthScheme.ofMac kgR g) saltGen H keep cover (swapAttacker (E := E) j h)}[¬ Vouched z.1.2] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨cks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨rs, -, hz⟩ := hz
  exact swap_breaks_vouched kg f kgR g H keep cover h hsame ks cks rs j z hz

/-- The attacker that posts requester `j`'s receipt as requester `e`, with any evidence. -/
def resignAttacker (j : J) (e : E) (h : Hdr) (σ : Ev) :
    OracleComp (Spec J E C Hdr T Ev) Unit := do
  let a1 ← ask (.challenge (.inl j))
  match a1 with
  | .challenge n1 c1 sc1 => do
    let r1 ← ask (.moderate n1 c1 sc1)
    match r1 with
    | .receipt (some rc1) => do
      let _ ← ask (.post (.inr e) h ⟨n1, sc1, rc1⟩ σ)
      pure ()
    | _ => pure ()
  | _ => pure ()

theorem resign_breaks_bound (mech : AuthScheme J SK M Ev) (j : J) (e : E)
    (hcol : ∀ r, H r (.inl j) = H r (.inr e)) (h : Hdr) (σ : Ev)
    (ks : Unit → K) (cks : J → SK) (rs : ℕ → S)
    (z : (Unit × WState J E S Hdr T) × AState C T × RState J M Ev)
    (hz : z ∈ support ((simulateQ (jointImpl (AuthScheme.ofMac kg f) ks mech cks)
      (inner H rs false cover (resignAttacker (E := E) j e h σ))).run
        (AuthState.init, AuthState.init))) :
    ¬ Bound z.1.2 := by
  simp [inner, resignAttacker, ask, wImpl, run_challenge, run_moderate, run_post,
    postOut, mechCheck, mechAfter, accState, WState.init, hcol] at hz
  subst_hz
  simp [Bound]

/-- If the commitment doesn't tell `j` from `e`, and the RP doesn't keep the requester, an
attacker that can authenticate as `e` redeems `j`'s payment, with probability 1, whatever the
requester mechanism. An RP that doesn't bind at all is the case of a constant `H`. -/
theorem resign_game (mech : AuthScheme J SK M Ev) (j : J) (e : E)
    (hcol : ∀ r, H r (.inl j) = H r (.inr e)) (h : Hdr) (σ : Ev)
    (saltGen : ProbComp (ℕ → S)) :
    Pr{let z ← game (AuthScheme.ofMac kg f) mech saltGen H false cover (resignAttacker (E := E) j e h σ)}[¬ Bound z.1.2] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨cks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨rs, -, hz⟩ := hz
  exact resign_breaks_bound kg f H cover mech j e hcol h σ ks cks rs z hz

end MoleGames.Requester
