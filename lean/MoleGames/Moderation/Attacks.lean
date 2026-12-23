import MoleGames.Moderation.Defs

/-!
# The three moderation attacks, as concrete adversaries

Each attack is an explicit adversary that wins with probability 1 against the draft (with the
relevant fix off), whatever the MAC is. They are stated for deterministic MACs
(`AuthScheme.ofMac`), the draft's example construction: the replay attack needs equal spend
parameters to give equal spend contexts, which a randomized signature or a fresh lookup handle
does not. These are the computational counterparts of the
Tamarin counterexamples for `S8_receipt_single_session`, `S9_receipt_bound_to_rp` under
`SHARED_RP_KEY`, and `S10_rp_revocation_enforced`.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Moderation

variable {M R N T : Type}

/-- Ask the honest parties one query. -/
def ask (q : Query M R N T) : OracleComp (Spec M R N T) (Answer R N T) :=
  (Spec M R N T).query q

/-- S8 attack (receipt replay across sessions): open two sessions at RP `r`, present once, and
send the one receipt to both sessions. Without `FIX_SPEND_NONCE` both sessions carry the same
spend context, so both accept. -/
def replayAttacker (r : R) (nf : N) : OracleComp (Spec M R N T) Unit := do
  let a1 ← ask (.challenge r)
  let a2 ← ask (.challenge r)
  match a1, a2 with
  | Answer.spendChallenge sid1 n o sc, .spendChallenge sid2 _ _ _ => do
    let b ← ask (.present r n o sc nf false)
    match b with
    | Answer.receipt rc => do
      let _ ← ask (.accept sid1 rc)
      let _ ← ask (.accept sid2 rc)
      pure ()
    | _ => pure ()
  | _, _ => pure ()

/-- S9 attack (cross-RP receipt under a shared platform key): RP `r2` opens a session; the
adversary presents its spend context to the Moderator as if it were for RP `r1`; the receipt the
Moderator issues for `r1` is accepted by `r2`. Without `FIX_ORIGIN` neither the spend context
nor the receipt names the RP. -/
def crossRPAttacker (r1 r2 : R) (nf : N) : OracleComp (Spec M R N T) Unit := do
  let a ← ask (.challenge r2)
  match a with
  | Answer.spendChallenge sid n o sc => do
    let b ← ask (.present r1 n o sc nf false)
    match b with
    | Answer.receipt rc => do
      let _ ← ask (.accept sid rc)
      pure ()
    | _ => pure ()
  | _ => pure ()

/-- S10 attack (client finalize skips the RP's revoke): present with a deferred update, let the
RP accept and revoke, then ask the Moderator `m` of RP `r` for the update with no refund
context. Without `FIX_ZERO_DEFAULT` the Moderator issues an `ok` update. -/
def finalizeAttacker (r : R) (m : M) (nf : N) : OracleComp (Spec M R N T) Unit := do
  let a ← ask (.challenge r)
  match a with
  | Answer.spendChallenge sid n o sc => do
    let b ← ask (.present r n o sc nf true)
    match b with
    | Answer.receipt rc => do
      let _ ← ask (.accept sid rc)
      let _ ← ask (.refund sid .blocked)
      let _ ← ask (.finalizeDefault m rc)
      pure ()
    | _ => pure ()
  | _ => pure ()

/-! ## Every run of each attack breaks its property, for every choice of keys -/

variable [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] {I K : Type}
  [DecidableEq I]
variable (kg : ProbComp (I → K)) (f : K → Msg R N T → T) (ks : I → K) (fx : Fixes) (keyOf : R → I)
  (mk : I → M)

/-- Without `FIX_SPEND_NONCE`, the replay attack makes two RP sessions accept one receipt. -/
theorem replay_breaks_S8 (r : R) (nf : N) (hfix : fx.spendNonce = false)
    (z : (Unit × ModState R N T) × AuthState I (Msg R N T) T)
    (hz : z ∈ support ((simulateQ (authImpl (AuthScheme.ofMac kg f) ks)
      (reduction fx keyOf mk (replayAttacker r nf))).run AuthState.init)) :
    ¬ S8 z.1.2.log := by
  simp [reduction, replayAttacker, ask, modImpl, challengeImpl, presentImpl, acceptImpl,
    ModState.init, nonceOf, hfix, nfUsed] at hz
  subst_hz
  simp [S8, rpAccKeys]

/-- Without `FIX_ORIGIN`, when RPs `r1` and `r2` share a key, RP `r2` accepts a receipt the
Moderator issued for RP `r1`. -/
theorem crossRP_breaks_S9 (r1 r2 : R) (nf : N) (hne : r1 ≠ r2) (hkey : keyOf r1 = keyOf r2)
    (hfix : fx.origin = false)
    (z : (Unit × ModState R N T) × AuthState I (Msg R N T) T)
    (hz : z ∈ support ((simulateQ (authImpl (AuthScheme.ofMac kg f) ks)
      (reduction fx keyOf mk (crossRPAttacker r1 r2 nf))).run AuthState.init)) :
    ¬ S9 keyOf z.1.2.log := by
  simp [reduction, crossRPAttacker, ask, modImpl, challengeImpl, presentImpl, acceptImpl,
    ModState.init, originOf, hfix, hkey, nfUsed] at hz
  subst_hz
  simp [S9, hne.symm, KeyLeaked]

/-- Without `FIX_ZERO_DEFAULT`, a client-initiated finalize gets an `ok` update for a receipt
the RP revoked. -/
theorem finalize_breaks_S10 (r : R) (nf : N) (hfix : fx.zeroDefault = false)
    (m : M) (hm : mk (keyOf r) = m)
    (z : (Unit × ModState R N T) × AuthState I (Msg R N T) T)
    (hz : z ∈ support ((simulateQ (authImpl (AuthScheme.ofMac kg f) ks)
      (reduction fx keyOf mk (finalizeAttacker r m nf))).run AuthState.init)) :
    ¬ S10 keyOf mk z.1.2.log := by
  subst hm
  simp [reduction, finalizeAttacker, ask, modImpl, challengeImpl, presentImpl, acceptImpl,
    refundImpl, finalizeDefaultImpl, ModState.init, defaultState, hfix, nfUsed] at hz
  subst_hz
  simp [S10, ModLeaked]

end MoleGames.Moderation
