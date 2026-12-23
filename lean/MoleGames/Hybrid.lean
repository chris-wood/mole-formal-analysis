import MoleGames.Lens

/-!
# Running one game's oracles inside a reduction

The composed game answers two games' oracles side by side (`QueryImpl.onFst`, `onSnd`), with
keys sampled independently. A reduction to one game runs the other game itself: it samples that
game's keys and answers its oracles on its own state. To sample, it needs coins, so its oracle
interface is `unifSpec + spec`: coin flips next to the oracles of the game it attacks
(`withCoins` answers the coins with the real ones).

* `run_coins`: a probabilistic computation run on the reduction's coins is that computation.
* `run_localR`, `run_localL`: running one game's oracles locally (`localR`, `localL`) and the
  other through the attacked game's oracles is the side-by-side run, up to how the outputs and
  states are grouped.
-/

open OracleComp OracleSpec

namespace MoleGames

variable {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
  {σ σ₁ σ₂ α β : Type}

/-- Coin flips, answered by the real coins, with the state left alone. -/
def coinImpl (σ : Type) : QueryImpl unifSpec (StateT σ ProbComp) := fun t =>
  (liftM (unifSpec.query t : ProbComp (unifSpec.Range t)) : StateT σ ProbComp _)

/-- An oracle game with coin flips beside its oracles. -/
def withCoins (impl : QueryImpl spec₁ (StateT σ ProbComp)) :
    QueryImpl (unifSpec + spec₁) (StateT σ ProbComp) :=
  coinImpl σ + impl

/-- A reduction's coin flip. -/
def coinsL : QueryImpl unifSpec (OracleComp (unifSpec + spec₁)) := fun t =>
  (unifSpec + spec₁).query (Sum.inl t)

/-- A reduction's query to the game it attacks. -/
def fwdR : QueryImpl spec₁ (OracleComp (unifSpec + spec₁)) := fun t =>
  (unifSpec + spec₁).query (Sum.inr t)

/-- Answer `spec₂` locally with `impl₂`, flipping coins as it needs, and forward `spec₁`. -/
def localR (impl₂ : QueryImpl spec₂ (StateT σ₂ ProbComp)) :
    QueryImpl (spec₁ + spec₂) (StateT σ₂ (OracleComp (unifSpec + spec₁))) :=
  (fun t => (liftM (fwdR (spec₁ := spec₁) t) : StateT σ₂ (OracleComp (unifSpec + spec₁)) _)) +
    (fun t => StateT.mk fun s => simulateQ (coinsL (spec₁ := spec₁)) ((impl₂ t).run s))

/-- Answer `spec₁` locally with `impl₁`, flipping coins as it needs, and forward `spec₂`. -/
def localL (impl₁ : QueryImpl spec₁ (StateT σ₁ ProbComp)) :
    QueryImpl (spec₁ + spec₂) (StateT σ₁ (OracleComp (unifSpec + spec₂))) :=
  (fun t => StateT.mk fun s => simulateQ (coinsL (spec₁ := spec₂)) ((impl₁ t).run s)) +
    (fun t => (liftM (fwdR (spec₁ := spec₂) t) : StateT σ₁ (OracleComp (unifSpec + spec₂)) _))

theorem run_coins (impl : QueryImpl spec₁ (StateT σ ProbComp)) (P : ProbComp β) (s : σ) :
    (simulateQ (withCoins impl) (simulateQ (coinsL (spec₁ := spec₁)) P)).run s =
      (fun y => (y, s)) <$> P := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    simp only [withCoins] at ih
    simp [withCoins, coinImpl, coinsL]
    exact bind_congr fun a => ih a s

theorem run_coins' (impl : QueryImpl spec₁ (StateT σ ProbComp)) (P : ProbComp β) (s : σ) :
    (simulateQ (coinImpl σ + impl) (simulateQ (coinsL (spec₁ := spec₁)) P)).run s =
      (fun y => (y, s)) <$> P :=
  run_coins impl P s

theorem run_localR (impl₁ : QueryImpl spec₁ (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec₂ (StateT σ₂ ProbComp)) (X : OracleComp (spec₁ + spec₂) α)
    (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ (withCoins impl₁) ((simulateQ (localR impl₂) X).run s₂)).run s₁ =
      (fun z => ((z.1, z.2.2), z.2.1)) <$>
        (simulateQ (QueryImpl.onFst (τ := σ₂) impl₁ + QueryImpl.onSnd (σ := σ₁) impl₂) X).run (s₁, s₂) := by
  induction X using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure x => simp
  | query_bind t k ih =>
    simp only [withCoins, localR] at ih
    rcases t with t | t
    · simp [localR, withCoins, fwdR, QueryImpl.onFst]
      exact bind_congr fun p => ih p.1 p.2 s₂
    · simp [localR, withCoins, QueryImpl.onSnd, run_coins']
      exact bind_congr fun p => ih p.1 s₁ p.2

theorem run_localL (impl₁ : QueryImpl spec₁ (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl spec₂ (StateT σ₂ ProbComp)) (X : OracleComp (spec₁ + spec₂) α)
    (s₁ : σ₁) (s₂ : σ₂) :
    (simulateQ (withCoins impl₂) ((simulateQ (localL impl₁) X).run s₁)).run s₂ =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (QueryImpl.onFst (τ := σ₂) impl₁ + QueryImpl.onSnd (σ := σ₁) impl₂) X).run (s₁, s₂) := by
  induction X using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure x => simp
  | query_bind t k ih =>
    simp only [withCoins, localL] at ih
    rcases t with t | t
    · simp [localL, withCoins, QueryImpl.onFst, run_coins']
      exact bind_congr fun p => ih p.1 p.2 s₂
    · simp [localL, withCoins, fwdR, QueryImpl.onSnd]
      exact bind_congr fun p => ih p.1 s₁ p.2

end MoleGames
