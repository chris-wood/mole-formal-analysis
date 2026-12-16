import MoleGames.Deps
import MoleGames.Endorsement.Invariant

/-!
# Endorsement theorems (S1, S2, S3a, S3b)
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Endorsement

variable {SK PK CK Cm Sig Ctx Dig Nf Prf Mod Breq : Type}
  [DecidableEq Ctx] [DecidableEq Dig] [DecidableEq Nf] [DecidableEq Mod] [DecidableEq Breq]

/-- VOLE-IHAT one-more unforgeability with bounded multishow (named assumption): some context
sees more than `L` accepted nullifiers per endorsement issued. -/
noncomputable def ihatOneMoreAdv (L : ℕ) (sch : IhatScheme SK PK CK Cm Sig Ctx Dig Nf Prf)
    {α : Type} (B : OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) α) : ℝ≥0∞ :=
  Pr{let z ← ihatExp L sch B}[z.2.oneMore = true]

/-- VOLE-IHAT non-malleability and nullifier unpredictability (named assumption): an accepted
statement carries an honest Client's nullifier for a statement that Client did not prove, or
an honest nullifier repeats. -/
noncomputable def ihatMalleateAdv (L : ℕ) (sch : IhatScheme SK PK CK Cm Sig Ctx Dig Nf Prf)
    {α : Type} (B : OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) α) : ℝ≥0∞ :=
  Pr{let z ← ihatExp L sch B}[z.2.malleated = true]

variable (L : ℕ) (sch : IhatScheme SK PK CK Cm Sig Ctx Dig Nf Prf)
  (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig)
  (A : OracleComp (Spec Mod Breq Cm Sig Nf Prf) Unit)

/-- Every reachable state of the endorsement game satisfies the invariant. -/
theorem inv_reachable (z : (Unit × EState Mod Breq Nf) × IState CK Ctx Dig Nf)
    (hz : z ∈ support (game L sch ctxRed digest A)) : Inv L ctxRed digest z.1.2 z.2 := by
  unfold game ihatExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨kp, -, hz⟩ := hz
  exact OracleComp.simulateQ_run_simulateQ_run_preservesInv (ihatImpl L sch kp.1 kp.2)
    (endImpl ctxRed digest) (Inv L ctxRed digest)
    (fun t s q h z hz => inv_step L sch kp.1 kp.2 ctxRed digest t s q h z hz) A _ _
    (inv_init L ctxRed digest) hz

/-- S1 and S2, counted: each Moderator accepts at most `presentation_limit` redemptions per
endorsement the Anchor issued. -/
theorem S1S2_game :
    Pr{let z ← game L sch ctxRed digest A}[¬ S1S2 L z.1.2.log] ≤
      ihatOneMoreAdv L sch (reduction ctxRed digest A) := by
  unfold ihatOneMoreAdv
  refine prEvent_mono_of_support (game L sch ctxRed digest A) _ _ fun z hz hn => ?_
  by_contra hq
  exact hn (S1S2_of_inv (inv_reachable L sch ctxRed digest A z hz) (by simpa using hq))

/-- S3a and S3b: an accepted redemption with an honest Client's nullifier is for the Moderator
and issuance request that Client redeemed for, given an injective `challenge_digest`. -/
theorem S3_game (hdig : Function.Injective fun p : Mod × Breq => digest p.1 p.2) :
    Pr{let z ← game L sch ctxRed digest A}[¬ S3 z.1.2.log] ≤
      ihatMalleateAdv L sch (reduction ctxRed digest A) := by
  unfold ihatMalleateAdv
  refine prEvent_mono_of_support (game L sch ctxRed digest A) _ _ fun z hz hn => ?_
  by_contra hq
  exact hn (S3_of_inv (inv_reachable L sch ctxRed digest A z hz) (by simpa using hq) hdig)

end MoleGames.Endorsement
