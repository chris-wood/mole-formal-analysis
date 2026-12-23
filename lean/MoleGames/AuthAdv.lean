import MoleGames.Deps
import MoleGames.Auth

/-!
# Authenticator assumptions, as advantages

All are probabilities in the authenticator game `authExp`. The moderation theorems are stated
against `ufAdv` (some verification accepted a message and value the tagging oracle never
returned) and `collAdv` (two issues on different messages returned the same value).

`ufAdv` splits into the three properties every deployment has to provide, which is the form the
draft's requirement takes. Each forgery is classified by the earlier issue of the same value, if
any, and by the role of the messages (`role : M → ρ`; in the moderation game the role is the
constructor of `Msg`: spend context, receipt or refund context):

* `freshAdv`, unforgeability within a role: a value accepted that was never issued at all;
* `roleAdv`, role separation: a value issued for a message of one role accepted for a message
  of another role;
* `bindAdv`, binding to contents: a value issued for a message accepted for a different message
  of the same role or under another index (another RP key, so another RP or Moderator).

`ufAdv_le_split` shows the three cover every forgery.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames

variable {I K M T : Type} [DecidableEq I] [DecidableEq M] [DecidableEq T]

/-- Forgery advantage of `B`: the probability that a verification query accepts a message and
value pair that the tagging oracle never produced under that index. For a deterministic MAC
this is UF-CMVA; for signatures it is strong unforgeability (SUF-CMA with a verification oracle
in place of the public key). -/
noncomputable def ufAdv (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← authExp sch B}[z.2.forged = true]

/-- Collision advantage of `B`: the probability that two tag queries on different
`(key index, message)` pairs return the same value. -/
noncomputable def collAdv (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← authExp sch B}[z.2.collided = true]

section split

variable {ρ : Type} (role : M → ρ)

/-- A forgery on a value that was never issued. -/
def Forgery.fresh (f : Forgery I M T) : Prop := f.2 = none

/-- A forgery on a value that was issued for a message of another role. -/
def Forgery.crossRole (f : Forgery I M T) : Prop :=
  ∃ p, f.2 = some p ∧ role p.2 ≠ role f.1.2.1

/-- A forgery on a value that was issued for another message of the same role, or under another
index. -/
def Forgery.rebound (f : Forgery I M T) : Prop :=
  ∃ p, f.2 = some p ∧ role p.2 = role f.1.2.1

/-- Unforgeability within a role. -/
noncomputable def freshAdv (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← authExp sch B}[∃ f ∈ z.2.forgeries, Forgery.fresh f]

/-- Role separation. -/
noncomputable def roleAdv (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← authExp sch B}[∃ f ∈ z.2.forgeries, Forgery.crossRole role f]

/-- Binding to contents and index. -/
noncomputable def bindAdv (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← authExp sch B}[∃ f ∈ z.2.forgeries, Forgery.rebound role f]

/-- Every forgery is of one of the three kinds. -/
theorem Forgery.cases (f : Forgery I M T) :
    f.fresh ∨ f.crossRole role ∨ f.rebound role := by
  rcases h : f.2 with _ | p
  · exact Or.inl h
  · by_cases hr : role p.2 = role f.1.2.1
    · exact Or.inr (Or.inr ⟨p, h, hr⟩)
    · exact Or.inr (Or.inl ⟨p, h, hr⟩)

/-- The forgery advantage is at most the sum of the three: an authenticator with all three
properties is unforgeable in the sense the moderation theorems use. -/
theorem ufAdv_le_split (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) :
    ufAdv sch B ≤ freshAdv sch B + roleAdv role sch B + bindAdv role sch B := by
  unfold ufAdv freshAdv roleAdv bindAdv
  refine le_trans (prEvent_mono_of_support (authExp sch B) _
    (fun z => ((∃ f ∈ z.2.forgeries, Forgery.fresh f) ∨
      (∃ f ∈ z.2.forgeries, Forgery.crossRole role f)) ∨
      (∃ f ∈ z.2.forgeries, Forgery.rebound role f)) fun z _ hz => ?_) ?_
  · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil z.2.forgeries
      (by simpa [AuthState.forged] using hz)
    rcases Forgery.cases role f with h | h | h
    · exact Or.inl (Or.inl ⟨f, hf, h⟩)
    · exact Or.inl (Or.inr ⟨f, hf, h⟩)
    · exact Or.inr ⟨f, hf, h⟩
  · refine le_trans (prEvent_or_le _ _ _) ?_
    gcongr
    exact prEvent_or_le _ _ _

/-- Each of the three is a kind of forgery. -/
theorem freshAdv_le_ufAdv (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) : freshAdv sch B ≤ ufAdv sch B :=
  prEvent_mono_of_support _ _ _ fun z _ ⟨f, hf, _⟩ => by
    simpa [AuthState.forged] using List.ne_nil_of_mem hf

theorem roleAdv_le_ufAdv (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) : roleAdv role sch B ≤ ufAdv sch B :=
  prEvent_mono_of_support _ _ _ fun z _ ⟨f, hf, _⟩ => by
    simpa [AuthState.forged] using List.ne_nil_of_mem hf

theorem bindAdv_le_ufAdv (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (AuthSpec I M T) α) : bindAdv role sch B ≤ ufAdv sch B :=
  prEvent_mono_of_support _ _ _ fun z _ ⟨f, hf, _⟩ => by
    simpa [AuthState.forged] using List.ne_nil_of_mem hf

end split

end MoleGames
