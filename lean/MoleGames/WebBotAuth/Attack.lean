import MoleGames.WebBotAuth.Binding

/-!
# Without the body digest, a signature vouches for any receipt

If the Web Bot Auth signature on the receipt POST covers only header components
(`cov = false`), an attacker keeps an honest operator's signature and swaps in a receipt of its
own:

1. operator `j` gets a challenge, pays, and signs its receipt POST with header components `h`;
2. the attacker gets a challenge committed to `j` (by replaying one of `j`'s signed requests) and
   pays for it with its own credential;
3. it posts its own body under `j`'s signature.

The RP accepts: the commitment matches `j`, the spend context and receipt are genuine, and the
signature verifies because it doesn't cover the body. So `Vouched` fails: the RP records that
operator `j` presented a payment `j` never presented. Receipt-to-key binding (`Bound`) still
holds, as `binding_std` says it must: the attacker's receipt was committed to `j`.

Stated for deterministic authenticators (`AuthScheme.ofMac` for both: the draft's HMAC, and a
deterministic signature scheme such as Ed25519, whose verification accepts the signer's output),
so that every run is the one described.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.WebBotAuth

variable {J E S C Hdr D T Sg K SK : Type}
  [DecidableEq J] [DecidableEq E] [DecidableEq C] [DecidableEq Hdr] [DecidableEq D]
  [DecidableEq T] [DecidableEq Sg]

/-- Ask the honest parties one query. -/
def ask (q : Query J E C Hdr T Sg) : OracleComp (Spec J E C Hdr T Sg) (Answer C T Sg) :=
  (Spec J E C Hdr T Sg).query q

/-- The body-swap attacker against honest operator `j`. -/
def swapAttacker (j : J) (h : Hdr) : OracleComp (Spec J E C Hdr T Sg) Unit := do
  let a1 ← ask (.challenge (.inl j))
  match a1 with
  | .challenge n1 c1 sc1 => do
    let r1 ← ask (.moderate n1 c1 sc1)
    match r1 with
    | .receipt (some rc1) => do
      let s1 ← ask (.sign j h ⟨n1, sc1, rc1⟩)
      match s1 with
      | .sig σ => do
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
  (kgS : ProbComp (J → SK)) (g : SK → Hdr × Option D → Sg)
  (H : S → J ⊕ E → C) (dg : Body T → D)

/-- Every run of the body-swap attack, with the digest left out, breaks `Vouched`. -/
theorem swap_breaks_vouched (ks : Unit → K) (sks : J → SK) (rs : ℕ → S) (j : J) (h : Hdr)
    (z : (Unit × WState J E S Hdr T) × AState C T × SState J Hdr D Sg)
    (hz : z ∈ support ((simulateQ (jointImpl (AuthScheme.ofMac kg f) ks (AuthScheme.ofMac kgS g) sks)
      (inner H rs false dg (swapAttacker (E := E) j h))).run (AuthState.init, AuthState.init))) :
    ¬ Vouched z.1.2 := by
  simp [inner, swapAttacker, ask, wImpl, run_challenge, run_moderate, run_sign, run_post,
    postOut, sigCheck, sigAfter, sigMsg, accState, WState.init] at hz
  subst_hz
  simp [Vouched]

/-- Without the body digest, the body-swap attacker breaks signature-to-receipt binding with
probability 1. -/
theorem swap_game (saltGen : ProbComp (ℕ → S)) (j : J) (h : Hdr) :
    Pr{let z ← game (AuthScheme.ofMac kg f) (AuthScheme.ofMac kgS g) saltGen H false dg (swapAttacker (E := E) j h)}[¬ Vouched z.1.2] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨sks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨rs, -, hz⟩ := hz
  exact swap_breaks_vouched kg f kgS g H dg ks sks rs j h z hz

end MoleGames.WebBotAuth
