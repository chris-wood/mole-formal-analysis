import MoleGames.Deps

/-!
# Running two oracle games side by side

`QueryImpl.onFst impl` answers queries with `impl` on the first half of a pair of states and
leaves the second half alone; `onSnd` is the mirror image. Their sum answers a computation that
asks both games' oracles, with each game keeping its own state. `run_onFst` and `run_onSnd` say
that a computation asking only one game's oracles runs exactly as it would alone.
-/

open OracleComp OracleSpec

namespace MoleGames

variable {ι : Type} {spec : OracleSpec ι} {σ τ α : Type}

/-- Answer queries with `impl` on the first half of the state. -/
def QueryImpl.onFst (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT (σ × τ) ProbComp) := fun t =>
  StateT.mk fun p => (fun x => (x.1, (x.2, p.2))) <$> (impl t).run p.1

/-- Answer queries with `impl` on the second half of the state. -/
def QueryImpl.onSnd (impl : QueryImpl spec (StateT τ ProbComp)) :
    QueryImpl spec (StateT (σ × τ) ProbComp) := fun t =>
  StateT.mk fun p => (fun x => (x.1, (p.1, x.2))) <$> (impl t).run p.2

theorem run_onFst (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α)
    (s : σ) (b : τ) :
    (simulateQ (QueryImpl.onFst (τ := τ) impl) oa).run (s, b) =
      (fun x => (x.1, (x.2, b))) <$> (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    simp [QueryImpl.onFst, ih]

theorem run_onSnd (impl : QueryImpl spec (StateT τ ProbComp)) (oa : OracleComp spec α)
    (s : σ) (b : τ) :
    (simulateQ (QueryImpl.onSnd (σ := σ) impl) oa).run (s, b) =
      (fun x => (x.1, (s, x.2))) <$> (simulateQ impl oa).run b := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure x => simp
  | query_bind t k ih =>
    simp [QueryImpl.onSnd, ih]

end MoleGames
