import MoleGames.Deps
import MoleGames.Credential.Invariant

/-!
# Credential theorems (S4 with H2, and S6)

There are several Moderators, and the adversary may corrupt any of them and learn its credential
key, like the `CorruptModerator` rule in the Tamarin model.

* `S4_game`: at each Moderator whose key did not leak, accepted presentations never outnumber
  Credentials it issued in the `ok` state, except with the one-more advantage of the reduction
  against VOLE-ACT. Blocked issuances add no budget.
* `S6_game`: per Credential, an honest Client's nullifier is accepted at an uncorrupted
  Moderator only if its request was issued `ok`, except with the honest-forgery advantage of the
  reduction.

The two VOLE-ACT flags are raised only at Moderators whose key has not leaked, so the
assumptions say nothing about a corrupted Moderator.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Credential

variable {M SK Req Resp Ctx Nf Pres : Type} [DecidableEq M] [DecidableEq Nf] [DecidableEq Req]

/-- VOLE-ACT one-more unforgeability advantage (named assumption). -/
noncomputable def actOneMoreAdv (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) α) : ℝ≥0∞ :=
  Pr{let z ← actExp sch B}[z.2.oneMore = true]

/-- VOLE-ACT honest-nullifier unforgeability advantage (named assumption): a presentation is
accepted under an honest Client's nullifier although no `ok` Credential was issued on its
request. -/
noncomputable def actHonestForgeAdv (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) α) : ℝ≥0∞ :=
  Pr{let z ← actExp sch B}[z.2.honestForged = true]

variable (sch : ActScheme M SK Req Resp Ctx Nf Pres)
  (A : OracleComp (Spec M SK Req Resp Ctx Nf Pres) Unit)

/-- Every reachable state of the credential game satisfies the invariant. -/
theorem inv_reachable (z : (Unit × CredState M Req Ctx Nf) × AState M Req Nf)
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

/-- S6 (`S6_revoked_credential_never_accepted`), per Credential. -/
theorem S6_game :
    Pr{let z ← game sch A}[¬ S6 z.1.2.log] ≤ actHonestForgeAdv sch (reduction A) := by
  unfold actHonestForgeAdv
  refine prEvent_mono_of_support (game sch A) _ _ fun z hz hn => ?_
  by_contra hq
  exact hn (S6_of_inv (inv_reachable sch A z hz) (by simpa using hq))

end MoleGames.Credential
