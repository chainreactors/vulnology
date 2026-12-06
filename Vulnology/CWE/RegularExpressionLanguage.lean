import Vulnology.CWE.RegularExpressionMatching

namespace CWE.RegularExpressionLanguage

/-- The intended language contains a word outside this expression's language. -/
def Misses (pattern : P) (accepts : P → I → Bool) (intended : I → Prop) : Prop :=
  ∃ i, intended i ∧ accepts pattern i = false

theorem misses_iff_not_contained (p : P) (accepts : P → I → Bool) (intended : I → Prop) :
    Misses p accepts intended ↔ ¬ ∀ i, intended i → accepts p i = true := by
  classical
  constructor
  · rintro ⟨i, member, miss⟩ contains
    exact Bool.noConfusion (miss.symm.trans (contains i member))
  · intro incomplete
    apply Classical.byContradiction
    intro noMiss
    apply incomplete
    intro i member
    cases h : accepts p i with
    | false => exact False.elim (noMiss ⟨i, member, h⟩)
    | true => rfl

/-- A single faithful non-match witnesses the language difference. -/
theorem of_observed {p : P} {i : I} {result : Option Bool} {intended : I → Prop} {accepts : P → I → Bool}
    (faithful : result = some (accepts p i))
    (miss : OverlyRestrictiveRegularExpression (RegularExpressionMatching.observed p i result intended) ()) :
    Misses p accepts intended := by
  obtain ⟨value, member⟩ := (observed_restrictive_iff ..).mp miss
  exact ⟨i, member, Option.some.inj (faithful.symm.trans value)⟩

/-- Absence of a witnessed miss proves containment when every intended input
has a completed, faithful observation. The observations may be partial elsewhere. -/
theorem misses_iff_observed {p : P} {accepts : P → I → Bool} {intended : I → Prop}
    (observed : I → Option Bool)
    (faithful : ∀ i b, observed i = some b → accepts p i = b)
    (complete : ∀ i, intended i → ∃ b, observed i = some b) :
    Misses p accepts intended ↔ ∃ i,
      OverlyRestrictiveRegularExpression (RegularExpressionMatching.observed p i (observed i) intended) () := by
  constructor
  · rintro ⟨i, member, miss⟩
    obtain ⟨b, result⟩ := complete i member
    have rejected : b = false := (faithful i b result).symm.trans miss
    exact ⟨i, (observed_restrictive_iff ..).mpr ⟨rejected ▸ result, member⟩⟩
  · rintro ⟨i, actual⟩
    obtain ⟨result, member⟩ := (observed_restrictive_iff ..).mp actual
    exact ⟨i, member, faithful i false result⟩

/-- Only the accepted word was observed; the missing intended word is still in scope. -/
theorem incomplete_sample :
    let accepts := fun (_ : Unit) (i : Bool) => i
    let intended := fun (_ : Bool) => True
    let observed := fun i : Bool => if i then some true else none
    Misses () accepts intended ∧ ¬ ∃ i,
      OverlyRestrictiveRegularExpression (RegularExpressionMatching.observed () i (observed i) intended) () := by
  refine ⟨⟨false, trivial, rfl⟩, ?_⟩
  rintro ⟨i, actual⟩
  obtain ⟨result, _⟩ := (observed_restrictive_iff ..).mp actual
  cases i <;> contradiction

end CWE.RegularExpressionLanguage
