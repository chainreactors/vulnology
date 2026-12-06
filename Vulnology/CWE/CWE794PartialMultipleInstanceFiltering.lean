import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE792UnfilteredInstances

/-! CWE-794, Variant. At least one original instance is filtered while another
instance of the same special element remains. They need not be adjacent. -/
namespace CWE

abbrev PartialMultipleInstanceFiltering (f : FilteringInstances Input Wire Meaning Occurrence Element)
    (input : Input) : Prop :=
  f.filtering.elements.flow.inScope input ∧ f.filtering.elements.received input ∧
    ∃ wire, f.filtering.IncompleteAt input wire ∧ ∃ element removed kept,
      f.Removed input wire removed element ∧ f.Remains input wire kept element

theorem partialMultipleInstances_imply_incompleteInstances
    {f : FilteringInstances Input Wire Meaning Occurrence Element} {input : Input}
    (h : PartialMultipleInstanceFiltering f input) : IncompleteInstanceFiltering f input := by
  rcases h with ⟨scope, received, wire, incomplete, element, _, kept, _, left⟩
  exact ⟨scope, received, wire, incomplete, kept, element, left⟩

end CWE
