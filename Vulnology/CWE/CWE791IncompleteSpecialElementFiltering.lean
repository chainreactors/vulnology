import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE790SpecialElementFiltering

/-! CWE-791, Base. Actual filtering of source special elements leaves a bad
interpretation on the same forwarded result. Missing filtering is separate. -/
namespace CWE

abbrev IncompleteSpecialElementFiltering (f : SpecialElementFiltering Input Wire Meaning)
    (input : Input) : Prop :=
  f.elements.flow.inScope input ∧ f.elements.received input ∧ ∃ wire, f.IncompleteAt input wire

theorem incompleteFiltering_implies_improperFiltering
    {f : SpecialElementFiltering Input Wire Meaning} {input : Input}
    (h : IncompleteSpecialElementFiltering f input) : ImproperSpecialElementFiltering f input := by
  rcases h with ⟨scope, received, wire, failure, _, _⟩
  exact ⟨scope, received, wire, failure⟩

theorem absentFiltering_excludes_incompleteFiltering
    {f : SpecialElementFiltering Input Wire Meaning} {input : Input}
    (absent : ∀ wire, ¬ f.applied input (f.source input) wire) :
    ¬ IncompleteSpecialElementFiltering f input := by
  rintro ⟨_, _, wire, _, applied, _⟩
  exact absent wire applied

end CWE
