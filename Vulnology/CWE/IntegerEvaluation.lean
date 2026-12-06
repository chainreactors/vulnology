import Vulnology.CWE.Calculation

/-! Executable bounded integer result policies shared by calculations and source adapters.
A checked rejection is a produced policy outcome, not an absent observation. -/
namespace CWE.IntegerEvaluation

def checkedValue (range : IntegerRange) (value : Int) : Option Int :=
  if range.lower ≤ value ∧ value ≤ range.upper then some value else none

theorem checkedValue_returns_exact_and_in_range {range : IntegerRange} {value result : Int}
    (returned : checkedValue range value = some result) : result = value ∧ range.Contains result := by
  unfold checkedValue at returned
  split at returned
  next valid =>
    have equal := Option.some.inj returned
    exact ⟨equal.symm, equal ▸ valid⟩
  next => cases returned

abbrev wrapping (range : IntegerRange) (approved : Int → Option Int → Prop) (used : Bool) :
    IntegerCalculation Int where
  calculation := {
    inScope := fun _ => True
    produced := fun input result => result = some (range.wrap input)
    correct := approved
    consumed := fun input result _ => used = true ∧ result = some (range.wrap input) }
  representation := fun _ => range
  exact := id
  producedRepresentable := by
    intro input value produced
    have equal := Option.some.inj produced
    rw [equal]
    exact range.wrap_in_range input

abbrev exactWrap (range : IntegerRange) (used : Bool := true) : IntegerCalculation Int :=
  wrapping range (fun input result => result = some input) used

abbrev intentionalWrap (range : IntegerRange) : IntegerCalculation Int :=
  wrapping range (fun input result => result = some (range.wrap input)) true

abbrev checked (range : IntegerRange) : IntegerCalculation Int where
  calculation := {
    inScope := fun _ => True
    produced := fun input result => result = checkedValue range input
    correct := fun input result => result = checkedValue range input
    consumed := fun input result _ => result = checkedValue range input }
  representation := fun _ => range
  exact := id
  producedRepresentable := by
    intro input value produced
    exact (checkedValue_returns_exact_and_in_range produced.symm).2

end CWE.IntegerEvaluation
