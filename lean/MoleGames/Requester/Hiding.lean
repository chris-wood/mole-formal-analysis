import MoleGames.Deps
import MoleGames.Basic

/-!
# The commitment hides the requester from the Moderator

The Moderator sees each spend context, so it sees `n` and `c = H r t`, with `t` the identifier of
the requester. It can often list the candidates (Web Bot Auth keys are published in directories)
and test each: hiding has to come from the salt `r`, which the RP keeps secret, from the Moderator
too. The key the RP shares with the Moderator can't be the key that salts are derived from.

The game lets the Moderator name, for each spend, two candidate identifiers `(t₀, t₁)`; it sees the
nonce and the commitment to `t_b` and must guess `b`. Linking two spends is a special case: ask
`(t, t)` and then `(t, t')`. The spend context's authenticator value adds nothing: in the MAC
deployment the Moderator holds the key and computes it from `(n, c)` itself, and in the other
deployments it is computed from `(n, c)` alone with the RP's own key, which a reduction samples.

The type of identifiers is arbitrary. If one of them stands for requests without authentication,
the results also say that the Moderator can't tell those from the others. This needs a commitment
in their spend contexts too (`Moderator.omission_leaks`).

## Assumptions

* `hideAdv`: multi-instance hiding of the salted hash. No adversary tells the oracle
  `(t₀, t₁) ↦ H r t₀` from `(t₀, t₁) ↦ H r t₁`, each answer with a fresh secret salt `r` drawn
  from `salt` (the answer also carries the query's index, which the adversary knows anyway).
  This is what `c` has to provide. It follows from single-instance hiding by a hybrid over the
  queries, and for `H` a random oracle with `κ`-bit salts it holds up to about
  `q·Q / 2^κ` for `q` spends and `Q` hash queries; neither step is mechanized here.
* `prfAdv`, for the stateless RP that derives `r = F k n`: the PRF is indistinguishable from
  fresh salts when queried at `0, 1, 2, …`. The inputs never repeat, and on distinct inputs a
  random function's outputs are independent fresh salts, so this is PRF security for an
  adversary that never repeats a query. The RP's nonces must therefore be distinct: a stateless
  RP that draws random nonces has to add the birthday bound on a nonce repeat, since a repeated
  nonce repeats the salt and so the commitment for the same key.

`hiding_fresh` is the fresh-salt case (exactly `hideAdv`), `hiding_prf` the PRF case.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Requester.Hiding

variable {S X C K : Type}

/-- What the Moderator asks for: a spend for one of two candidate requesters. It sees the
nonce and the commitment. -/
@[reducible] def VSpec (X C : Type) := (X × X) →ₒ (ℕ × C)

/-- The RP's salt source: the next nonce and its salt. -/
@[reducible] def SSpec (S : Type) := Unit →ₒ (ℕ × S)

/-- The candidate a bit picks. -/
def pick (b : Bool) (tt : X × X) : X := if b then tt.2 else tt.1

/-- The RP answers the Moderator in world `b`, drawing each salt from its salt source. -/
def viewImpl (H : S → X → C) (b : Bool) : QueryImpl (VSpec X C) (OracleComp (SSpec S)) :=
  fun tt => do
    let p ← ((SSpec S).query () : OracleComp (SSpec S) (ℕ × S))
    return (p.1, H p.2 (pick b tt))

/-- Salts from a PRF under the RP's key, at the nonces `0, 1, 2, …`. -/
def prfImpl (F : K → ℕ → S) (k : K) : QueryImpl (SSpec S) (StateT ℕ ProbComp) := fun _ => do
  let n ← get
  set (n + 1)
  return (n, F k n)

/-- Fresh salts. -/
def freshImpl (salt : ProbComp S) : QueryImpl (SSpec S) (StateT ℕ ProbComp) := fun _ => do
  let n ← get
  set (n + 1)
  let r ← (salt : ProbComp S)
  return (n, r)

/-- The multi-instance hiding oracle in world `b`. -/
def hideImpl (H : S → X → C) (salt : ProbComp S) (b : Bool) :
    QueryImpl (VSpec X C) (StateT ℕ ProbComp) := fun tt => do
  let n ← get
  set (n + 1)
  let r ← (salt : ProbComp S)
  return (n, H r (pick b tt))

/-- The PRF game, real side. -/
def prfExp (F : K → ℕ → S) (kg : ProbComp K) (B : OracleComp (SSpec S) Bool) :
    ProbComp (Bool × ℕ) := do
  let k ← kg
  (simulateQ (prfImpl F k) B).run 0

/-- The PRF game, fresh side. -/
def freshExp (salt : ProbComp S) {α : Type} (B : OracleComp (SSpec S) α) : ProbComp (α × ℕ) :=
  (simulateQ (freshImpl salt) B).run 0

/-- PRF advantage (named assumption). -/
noncomputable def prfAdv (F : K → ℕ → S) (kg : ProbComp K) (salt : ProbComp S)
    (B : OracleComp (SSpec S) Bool) : ℝ :=
  |(Pr{let z ← prfExp F kg B}[z.1 = true]).toReal -
    (Pr{let z ← freshExp salt B}[z.1 = true]).toReal|

/-- The hiding game in world `b`. -/
def hideExp (H : S → X → C) (salt : ProbComp S) (b : Bool) {α : Type}
    (A : OracleComp (VSpec X C) α) : ProbComp (α × ℕ) :=
  (simulateQ (hideImpl H salt b) A).run 0

/-- Multi-instance hiding advantage (named assumption). -/
noncomputable def hideAdv (H : S → X → C) (salt : ProbComp S) (A : OracleComp (VSpec X C) Bool) :
    ℝ :=
  |(Pr{let z ← hideExp H salt false A}[z.1 = true]).toReal -
    (Pr{let z ← hideExp H salt true A}[z.1 = true]).toReal|

section Theorems

variable (H : S → X → C) (salt : ProbComp S) (F : K → ℕ → S) (kg : ProbComp K)
  (A : OracleComp (VSpec X C) Bool)

/-- With fresh salts, the RP's answers are the hiding oracle. -/
theorem fresh_compose (b : Bool) : (freshImpl salt ∘ₛ viewImpl H b) = hideImpl H salt b := by
  funext tt
  apply StateT.ext
  intro n
  simp [QueryImpl.apply_compose, viewImpl, freshImpl, hideImpl]

theorem freshExp_view (b : Bool) :
    freshExp salt (simulateQ (viewImpl H b) A) = hideExp H salt b A := by
  unfold freshExp hideExp
  rw [← QueryImpl.simulateQ_compose, fresh_compose]

/-- The Moderator's advantage when the RP uses fresh salts. -/
noncomputable def viewAdvFresh : ℝ :=
  |(Pr{let z ← freshExp salt (simulateQ (viewImpl H false) A)}[z.1 = true]).toReal -
    (Pr{let z ← freshExp salt (simulateQ (viewImpl H true) A)}[z.1 = true]).toReal|

/-- The Moderator's advantage when the RP derives the salts from a PRF. -/
noncomputable def viewAdvPRF : ℝ :=
  |(Pr{let z ← prfExp F kg (simulateQ (viewImpl H false) A)}[z.1 = true]).toReal -
    (Pr{let z ← prfExp F kg (simulateQ (viewImpl H true) A)}[z.1 = true]).toReal|

/-- **Hiding, fresh salts**: the Moderator's advantage is exactly the hiding advantage. -/
theorem hiding_fresh : viewAdvFresh H salt A = hideAdv H salt A := by
  unfold viewAdvFresh hideAdv
  rw [freshExp_view, freshExp_view]

theorem tri3 (a b c d : ℝ) : |a - b| ≤ |a - c| + |c - d| + |b - d| := by
  calc |a - b| ≤ |a - c| + |c - b| := abs_sub_le a c b
    _ ≤ |a - c| + (|c - d| + |d - b|) := by gcongr; exact abs_sub_le c d b
    _ = |a - c| + |c - d| + |b - d| := by rw [abs_sub_comm d b]; ring

/-- **Hiding, PRF-derived salts**: the Moderator's advantage is at most the hiding advantage
plus the PRF advantage of the two distinguishers it yields. -/
theorem hiding_prf :
    viewAdvPRF H F kg A ≤
      prfAdv F kg salt (simulateQ (viewImpl H false) A) + hideAdv H salt A +
        prfAdv F kg salt (simulateQ (viewImpl H true) A) := by
  unfold viewAdvPRF prfAdv hideAdv
  rw [freshExp_view, freshExp_view]
  exact tri3 _ _ _ _

end Theorems

end MoleGames.Requester.Hiding
