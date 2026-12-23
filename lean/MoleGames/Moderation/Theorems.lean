import MoleGames.AuthAdv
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
| `S10_game_nonce` | `S10_rp_revocation_enforced` | `ufAdv + collAdv` | `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE` |
| `S10b_game` | `S10b_refund_context_integrity` | `ufAdv` | — |

and the three attacks, each winning with probability `1` with its fix off.

There may be any number of Moderators: each key `i` belongs to Moderator `mk i`, and each
Moderator has its own nullifier set and its own deferred updates. S5 is per Moderator, as in
Tamarin.

The adversary may leak any RP key (`corrupt`) and then MAC with it (`forge`). As in Tamarin,
S7 and S9 then say "or the accepting RP's key leaked earlier", and S10 and S10b "or the key of
some RP of the issuing Moderator leaked". S5 and S8 need no such escape. A Moderator compromise
(Tamarin `CorruptModerator`) leaks the keys of all its RPs, which is `corrupt` on each of them.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Moderation

variable {M R N T I K : Type} [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]
variable (sch : AuthScheme I K (Msg R N T) T) (fx : Fixes) (keyOf : R → I) (mk : I → M)
  (A : Adversary M R N T)

/-- Every reachable state of the moderation game satisfies the invariant. -/
theorem inv_reachable (z : (Unit × ModState R N T) × MState I R N T)
    (hz : z ∈ support (game sch fx keyOf mk A)) : Inv fx keyOf mk z.1.2 z.2 := by
  unfold game authExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  exact OracleComp.simulateQ_run_simulateQ_run_preservesInv (authImpl sch ks) (modImpl fx keyOf mk)
    (Inv fx keyOf mk) (fun t s q h z hz => inv_step sch ks fx keyOf mk t s q h z hz) A _ _
    (inv_init fx keyOf mk) hz

/-- S5: each Moderator accepts a nullifier at most once, with certainty. -/
theorem S5_game : Pr{let z ← game sch fx keyOf mk A}[¬ S5 keyOf mk z.1.2.log] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
    not_not.mpr (S5_of_inv (inv_reachable sch fx keyOf mk A z hz))

/-- An event that only happens in states where the MAC game's forgery flag is up is bounded
by the forgery advantage of the reduction. -/
theorem le_ufAdv (P : List (Event R N T) → Prop)
    (hP : ∀ s q, Inv fx keyOf mk s q → q.forged = false → P s.log) :
    Pr{let z ← game sch fx keyOf mk A}[¬ P z.1.2.log] ≤ ufAdv sch (reduction fx keyOf mk A) := by
  unfold ufAdv
  refine prEvent_mono_of_support (game sch fx keyOf mk A) _ _ fun z hz hn => ?_
  by_contra hf
  exact hn (hP _ _ (inv_reachable sch fx keyOf mk A z hz) (by simpa using hf))

/-- S7: a receipt the RP accepts came from the Moderator for that nullifier and context. -/
theorem S7_game :
    Pr{let z ← game sch fx keyOf mk A}[¬ S7 keyOf z.1.2.log] ≤ ufAdv sch (reduction fx keyOf mk A) :=
  le_ufAdv sch fx keyOf mk A _ fun _ _ h hf => S7_of_inv h hf

/-- S9: a receipt accepted at an RP was issued for that RP, given per-RP keys or the origin
fix. -/
theorem S9_game (hfix : Function.Injective keyOf ∨ fx.origin = true) :
    Pr{let z ← game sch fx keyOf mk A}[¬ S9 keyOf z.1.2.log] ≤ ufAdv sch (reduction fx keyOf mk A) :=
  le_ufAdv sch fx keyOf mk A _ fun _ _ h hf => S9_of_inv h hf hfix

/-- S10b: every update an RP or Client finalizes carries the Moderator's tag. -/
theorem S10b_game :
    Pr{let z ← game sch fx keyOf mk A}[¬ S10b keyOf mk z.1.2.log] ≤ ufAdv sch (reduction fx keyOf mk A) :=
  le_ufAdv sch fx keyOf mk A _ fun _ _ h hf => S10b_of_inv h hf

/-- S10: an RP's revocation is the state the Moderator finalizes, given the zero-default and
one-update fixes. -/
theorem S10_game (hzero : fx.zeroDefault = true) (hone : fx.oneUpdate = true) :
    Pr{let z ← game sch fx keyOf mk A}[¬ S10 keyOf mk z.1.2.log] ≤ ufAdv sch (reduction fx keyOf mk A) :=
  le_ufAdv sch fx keyOf mk A _ fun _ _ h hf => S10_of_inv h hf hzero hone

/-- S10 through the spend-nonce fix instead of the one-update fix: with fresh spend nonces a
receipt is accepted in one RP session only, and that session decides once. -/
theorem S10_game_nonce (hzero : fx.zeroDefault = true) (hnonce : fx.spendNonce = true) :
    Pr{let z ← game sch fx keyOf mk A}[¬ S10 keyOf mk z.1.2.log] ≤
      ufAdv sch (reduction fx keyOf mk A) + collAdv sch (reduction fx keyOf mk A) := by
  unfold ufAdv collAdv
  refine le_trans (prEvent_mono_of_support (game sch fx keyOf mk A) _
    (fun z => z.2.forged = true ∨ z.2.collided = true) fun z hz hn => ?_) (prEvent_or_le _ _ _)
  by_contra hfc
  simp only [not_or, Bool.not_eq_true] at hfc
  exact hn (S10_of_inv_nonce (inv_reachable sch fx keyOf mk A z hz) hfc.1 hfc.2 hzero hnonce)

/-- S8: a receipt is accepted in at most one RP session, given the spend-nonce fix. -/
theorem S8_game (hfix : fx.spendNonce = true) :
    Pr{let z ← game sch fx keyOf mk A}[¬ S8 z.1.2.log] ≤ collAdv sch (reduction fx keyOf mk A) := by
  unfold collAdv
  refine prEvent_mono_of_support (game sch fx keyOf mk A) _ _ fun z hz hn => ?_
  by_contra hc
  exact hn (S8_of_inv (inv_reachable sch fx keyOf mk A z hz) (by simpa using hc) hfix)

/-! ## Against the three authenticator properties

The same bounds, stated against the three properties every deployment has to provide
(`AuthAdv`): unforgeability within a role, role separation, and binding to contents and index.
-/

/-- The three properties of the authenticator, on the reduction. -/
noncomputable def splitAdv : ℝ≥0∞ :=
  freshAdv sch (reduction fx keyOf mk A) + roleAdv Msg.role sch (reduction fx keyOf mk A) +
    bindAdv Msg.role sch (reduction fx keyOf mk A)

theorem S7_game_split :
    Pr{let z ← game sch fx keyOf mk A}[¬ S7 keyOf z.1.2.log] ≤ splitAdv sch fx keyOf mk A :=
  (S7_game sch fx keyOf mk A).trans (ufAdv_le_split _ _ _)

theorem S9_game_split (hfix : Function.Injective keyOf ∨ fx.origin = true) :
    Pr{let z ← game sch fx keyOf mk A}[¬ S9 keyOf z.1.2.log] ≤ splitAdv sch fx keyOf mk A :=
  (S9_game sch fx keyOf mk A hfix).trans (ufAdv_le_split _ _ _)

theorem S10b_game_split :
    Pr{let z ← game sch fx keyOf mk A}[¬ S10b keyOf mk z.1.2.log] ≤ splitAdv sch fx keyOf mk A :=
  (S10b_game sch fx keyOf mk A).trans (ufAdv_le_split _ _ _)

theorem S10_game_split (hzero : fx.zeroDefault = true) (hone : fx.oneUpdate = true) :
    Pr{let z ← game sch fx keyOf mk A}[¬ S10 keyOf mk z.1.2.log] ≤ splitAdv sch fx keyOf mk A :=
  (S10_game sch fx keyOf mk A hzero hone).trans (ufAdv_le_split _ _ _)

theorem S10_game_nonce_split (hzero : fx.zeroDefault = true) (hnonce : fx.spendNonce = true) :
    Pr{let z ← game sch fx keyOf mk A}[¬ S10 keyOf mk z.1.2.log] ≤
      splitAdv sch fx keyOf mk A + collAdv sch (reduction fx keyOf mk A) :=
  (S10_game_nonce sch fx keyOf mk A hzero hnonce).trans (by
    gcongr
    exact ufAdv_le_split _ _ _)

/-! ## The attacks, at the level of the game

Against the draft's deterministic MAC construction, for any MAC `f` and key generation `kg`. -/

section attacks

variable (kg : ProbComp (I → K)) (f : K → Msg R N T → T)

/-- Without `FIX_SPEND_NONCE`, the replay adversary breaks S8 with probability 1. -/
theorem replay_game (r : R) (nf : N) (hfix : fx.spendNonce = false) :
    Pr{let z ← game (AuthScheme.ofMac kg f) fx keyOf mk (replayAttacker r nf)}[¬ S8 z.1.2.log] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game authExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  exact replay_breaks_S8 kg f ks fx keyOf mk r nf hfix z hz

/-- With one key shared by two RPs and no `FIX_ORIGIN`, the cross-RP adversary breaks S9 with
probability 1. -/
theorem crossRP_game (r1 r2 : R) (nf : N) (hne : r1 ≠ r2) (hkey : keyOf r1 = keyOf r2)
    (hfix : fx.origin = false) :
    Pr{let z ← game (AuthScheme.ofMac kg f) fx keyOf mk (crossRPAttacker r1 r2 nf)}[¬ S9 keyOf z.1.2.log] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game authExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  exact crossRP_breaks_S9 kg f ks fx keyOf mk r1 r2 nf hne hkey hfix z hz

/-- Without `FIX_ZERO_DEFAULT`, the finalize adversary breaks S10 with probability 1. -/
theorem finalize_game (r : R) (nf : N) (hfix : fx.zeroDefault = false) (m : M)
    (hm : mk (keyOf r) = m) :
    Pr{let z ← game (AuthScheme.ofMac kg f) fx keyOf mk (finalizeAttacker r m nf)}[¬ S10 keyOf mk z.1.2.log] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game authExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  exact finalize_breaks_S10 kg f ks fx keyOf mk r nf hfix m hm z hz

end attacks

end MoleGames.Moderation
