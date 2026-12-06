import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SpecialElementFiltering

/-! CWE-790, Class. Required filtering is missing or incorrect at an actual
downstream boundary where special elements change the intended interpretation. -/
namespace CWE

abbrev ImproperSpecialElementFiltering (f : SpecialElementFiltering Input Wire Meaning)
    (input : Input) : Prop :=
  f.elements.flow.inScope input ∧ f.elements.received input ∧ ∃ wire, f.FailureAt input wire

theorem improperFiltering_implies_improperSpecialElementNeutralization
    {f : SpecialElementFiltering Input Wire Meaning} {input : Input}
    (h : ImproperSpecialElementFiltering f input) : ImproperSpecialElementNeutralization f.elements input := by
  rcases h with ⟨scope, received, wire, _, _, outcome, changed⟩
  exact ⟨scope, received, wire, outcome, changed⟩

theorem safeForwardedInterpretations_exclude_improperFiltering
    {f : SpecialElementFiltering Input Wire Meaning}
    (safe : ∀ input wire outcome, f.elements.flow.inScope input → f.elements.received input →
      f.forwarded input wire → f.elements.flow.produced input wire →
        f.elements.flow.interpret wire outcome → f.elements.intended input outcome)
    (input : Input) : ¬ ImproperSpecialElementFiltering f input := by
  rintro ⟨scope, received, wire, _, forwarded, outcome, produced, _, interpreted, changed⟩
  exact changed (safe input wire outcome scope received forwarded produced interpreted)

end CWE
