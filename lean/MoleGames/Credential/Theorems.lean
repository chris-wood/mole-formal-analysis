import MoleGames.Deps
import MoleGames.Credential.Invariant

/-!
# Credential theorem (S4, with S6 and H2)

Accepted presentations never outnumber Credentials the Moderator issued in the `ok` state,
except with the one-more advantage of the reduction against VOLE-ACT. Blocked issuances add no
budget, which is the counted form of S6 (`S6_revoked_credential_never_accepted`), not the full per-credential S6.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Credential

variable {SK Req Resp Ctx Nf Pres : Type} [DecidableEq Nf]

/-- VOLE-ACT one-more unforgeability advantage (named assumption). -/
noncomputable def actOneMoreAdv (sch : ActScheme SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (ActSpec Req Resp Ctx Nf Pres) α) : ℝ≥0∞ :=
  Pr{let z ← actExp sch B}[z.2.oneMore = true]

variable (sch : ActScheme SK Req Resp Ctx Nf Pres) (A : OracleComp (Spec Req Resp Ctx Nf Pres) Unit)

/-- Every reachable state of the credential game satisfies the invariant. -/
theorem inv_reachable (z : (Unit × CredState Req Ctx Nf) × AState Nf)
    (hz : z ∈ support (game sch A)) : Inv z.1.2 z.2 := by
  unfold game actExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨sk, -, hz⟩ := hz
  exact OracleComp.simulateQ_run_simulateQ_run_preservesInv (actImpl sch sk) credImpl Inv
    (fun t s q h z hz => inv_step sch sk t s q h z hz) A _ _ inv_init hz

/-- S4, counted. -/
theorem S4_game :
    Pr{let z ← game sch A}[¬ S4 z.1.2.log] ≤ actOneMoreAdv sch (reduction A) := by
  unfold actOneMoreAdv
  refine prEvent_mono_of_support (game sch A) _ _ fun z hz hn => ?_
  by_contra hq
  exact hn (S4_of_inv (inv_reachable sch A z hz) (by simpa using hq))

end MoleGames.Credential
