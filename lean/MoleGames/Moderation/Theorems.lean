import MoleGames.MacAdv
import MoleGames.Moderation.Props
import MoleGames.Moderation.Attacks

/-!
# Moderation theorems

The probability bounds for the moderation properties, each against any adversary `A`:

| Theorem | Tamarin lemma | Bound | Needs |
|---|---|---|---|
| `S5_game` | `S5_one_acceptance_per_credential` | `0` | nothing |
| `S7_game` | `S7_receipt_implies_presentation` | `ufAdv` | — |
| `S8_game` | `S8_receipt_single_session` | `collAdv` | `FIX_SPEND_NONCE` |
| `S9_game` | `S9_receipt_bound_to_rp` | `ufAdv` | per-RP keys or `FIX_ORIGIN` |
| `S10_game` | `S10_rp_revocation_enforced` | `ufAdv` | `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE` |
| `S10b_game` | `S10b_refund_context_integrity` | `ufAdv` | — |

and the three attacks, each winning with probability `1` with its fix off.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Moderation

variable {R N T I K : Type} [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]
variable (sch : MacScheme I K (Msg R N T) T) (fx : Fixes) (keyOf : R → I) (A : Adversary R N T)

/-- Every reachable state of the moderation game satisfies the invariant. -/
theorem inv_reachable (z : (Unit × ModState R N T) × MState I R N T)
    (hz : z ∈ support (game sch fx keyOf A)) : Inv fx keyOf z.1.2 z.2 := by
  unfold game macExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  exact OracleComp.simulateQ_run_simulateQ_run_preservesInv (macImpl sch ks) (modImpl fx keyOf)
    (Inv fx keyOf) (fun t s q h z hz => inv_step sch ks fx keyOf t s q h z hz) A _ _
    (inv_init fx keyOf) hz

/-- S5: a nullifier is accepted at most once, with certainty. -/
theorem S5_game : Pr{let z ← game sch fx keyOf A}[¬ S5 z.1.2.log] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
    not_not.mpr (S5_of_inv (inv_reachable sch fx keyOf A z hz))

/-- An event that only happens in states where the MAC game's forgery flag is up is bounded
by the forgery advantage of the reduction. -/
theorem le_ufAdv (P : List (Event R N T) → Prop)
    (hP : ∀ s q, Inv fx keyOf s q → q.forged = false → P s.log) :
    Pr{let z ← game sch fx keyOf A}[¬ P z.1.2.log] ≤ ufAdv sch (reduction fx keyOf A) := by
  unfold ufAdv
  refine prEvent_mono_of_support (game sch fx keyOf A) _ _ fun z hz hn => ?_
  by_contra hf
  exact hn (hP _ _ (inv_reachable sch fx keyOf A z hz) (by simpa using hf))

/-- S7: a receipt the RP accepts came from the Moderator for that nullifier and context. -/
theorem S7_game :
    Pr{let z ← game sch fx keyOf A}[¬ S7 z.1.2.log] ≤ ufAdv sch (reduction fx keyOf A) :=
  le_ufAdv sch fx keyOf A _ fun _ _ h hf => S7_of_inv h hf

/-- S9: a receipt accepted at an RP was issued for that RP, given per-RP keys or the origin
fix. -/
theorem S9_game (hfix : Function.Injective keyOf ∨ fx.origin = true) :
    Pr{let z ← game sch fx keyOf A}[¬ S9 z.1.2.log] ≤ ufAdv sch (reduction fx keyOf A) :=
  le_ufAdv sch fx keyOf A _ fun _ _ h hf => S9_of_inv h hf hfix

/-- S10b: every update an RP or Client finalizes carries the Moderator's tag. -/
theorem S10b_game :
    Pr{let z ← game sch fx keyOf A}[¬ S10b z.1.2.log] ≤ ufAdv sch (reduction fx keyOf A) :=
  le_ufAdv sch fx keyOf A _ fun _ _ h hf => S10b_of_inv h hf

/-- S10: an RP's revocation is the state the Moderator finalizes, given the zero-default and
one-update fixes. -/
theorem S10_game (hzero : fx.zeroDefault = true) (hone : fx.oneUpdate = true) :
    Pr{let z ← game sch fx keyOf A}[¬ S10 z.1.2.log] ≤ ufAdv sch (reduction fx keyOf A) :=
  le_ufAdv sch fx keyOf A _ fun _ _ h hf => S10_of_inv h hf hzero hone

/-- S8: a receipt is accepted in at most one RP session, given the spend-nonce fix. -/
theorem S8_game (hfix : fx.spendNonce = true) :
    Pr{let z ← game sch fx keyOf A}[¬ S8 z.1.2.log] ≤ collAdv sch (reduction fx keyOf A) := by
  unfold collAdv
  refine prEvent_mono_of_support (game sch fx keyOf A) _ _ fun z hz hn => ?_
  by_contra hc
  exact hn (S8_of_inv (inv_reachable sch fx keyOf A z hz) (by simpa using hc) hfix)

/-! ## The attacks, at the level of the game -/

/-- Without `FIX_SPEND_NONCE`, the replay adversary breaks S8 with probability 1. -/
theorem replay_game (r : R) (nf : N) (hfix : fx.spendNonce = false) :
    Pr{let z ← game sch fx keyOf (replayAttacker r nf)}[¬ S8 z.1.2.log] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game macExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  exact replay_breaks_S8 sch ks fx keyOf r nf hfix z hz

/-- With one key shared by two RPs and no `FIX_ORIGIN`, the cross-RP adversary breaks S9 with
probability 1. -/
theorem crossRP_game (r1 r2 : R) (nf : N) (hne : r1 ≠ r2) (hkey : keyOf r1 = keyOf r2)
    (hfix : fx.origin = false) :
    Pr{let z ← game sch fx keyOf (crossRPAttacker r1 r2 nf)}[¬ S9 z.1.2.log] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game macExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  exact crossRP_breaks_S9 sch ks fx keyOf r1 r2 nf hne hkey hfix z hz

/-- Without `FIX_ZERO_DEFAULT`, the finalize adversary breaks S10 with probability 1. -/
theorem finalize_game (r : R) (nf : N) (hfix : fx.zeroDefault = false) :
    Pr{let z ← game sch fx keyOf (finalizeAttacker r nf)}[¬ S10 z.1.2.log] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game macExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  exact finalize_breaks_S10 sch ks fx keyOf r nf hfix z hz

end MoleGames.Moderation
