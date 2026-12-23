import VCVio.OracleComp.SimSemantics.SimulateQ
import VCVio.OracleComp.SimSemantics.StateT.Basic
import VCVio.OracleComp.ProbComp.Basic
import VCVio.EvalDist.Monad.Support
import VCVio.OracleComp.SimSemantics.Append.Core

/-!
# Basic helpers

Event logs are lists with the newest event first. `AllPrec P log` says that every event `e` in the
log satisfies `P e earlier`, where `earlier` is the part of the log recorded before `e`. This is
how the Tamarin "`#j < #i`" ordering in a lemma is stated over a log.
-/

namespace MoleGames

/-- Every event satisfies `P` with respect to the events recorded before it. -/
def AllPrec {α : Type} (P : α → List α → Prop) : List α → Prop
  | [] => True
  | e :: l => P e l ∧ AllPrec P l

@[simp] theorem AllPrec_nil {α : Type} (P : α → List α → Prop) : AllPrec P [] := trivial

@[simp] theorem AllPrec_cons {α : Type} (P : α → List α → Prop) (e : α) (l : List α) :
    AllPrec P (e :: l) ↔ P e l ∧ AllPrec P l := Iff.rfl

/-- An event of a log that satisfies `AllPrec P` satisfies `P` against some suffix of the log. -/
theorem AllPrec.exists_of_mem {α : Type} {P : α → List α → Prop} :
    ∀ {l : List α} {e : α}, AllPrec P l → e ∈ l → ∃ l', l' <:+ l ∧ P e l'
  | [], _, _, h => absurd h (List.not_mem_nil)
  | x :: l, e, ⟨hx, hl⟩, h => by
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact ⟨l, List.suffix_cons _ l, hx⟩
      · obtain ⟨l', hs, hp⟩ := AllPrec.exists_of_mem hl h
        exact ⟨l', hs.trans (List.suffix_cons x l), hp⟩

end MoleGames

namespace MoleGames

/-- `AllPrec` is monotone in its predicate. -/
theorem AllPrec.imp {α : Type} {P Q : α → List α → Prop} (h : ∀ e l, P e l → Q e l) :
    ∀ {l : List α}, AllPrec P l → AllPrec Q l
  | [], _ => trivial
  | _ :: _, ⟨hx, hl⟩ => ⟨h _ _ hx, AllPrec.imp h hl⟩

end MoleGames

namespace MoleGames

set_option hygiene false in
/-- Substitute a support hypothesis `hz` of one of the shapes the honest-party handlers produce:
an equation, or an equation under an issued value (a tag, signature or handle) drawn from the
authenticator's `issue`. -/
macro "subst_hz" : tactic => `(tactic| first
  | subst hz
  | (obtain ⟨_, -, rfl⟩ := hz)
  | (obtain ⟨_, -, hz⟩ := hz; subst hz)
  | (obtain ⟨_, ⟨_, -, rfl⟩⟩ := hz)
  | (obtain ⟨_, _, rfl⟩ := hz))

set_option hygiene false in
/-- As `subst_hz`, for a hypothesis named `hz'`. -/
macro "subst_hz'" : tactic => `(tactic| first
  | subst hz'
  | (obtain ⟨_, -, rfl⟩ := hz')
  | (obtain ⟨_, -, hz'⟩ := hz'; subst hz')
  | (obtain ⟨_, _, rfl⟩ := hz'))

end MoleGames
