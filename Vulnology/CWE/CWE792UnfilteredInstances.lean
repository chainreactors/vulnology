import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE791IncompleteSpecialElementFiltering

/-! CWE-792, Variant. One or more original required-to-remove instances
survive the actual filter on this same forwarded output. -/
namespace CWE

abbrev IncompleteInstanceFiltering (f : FilteringInstances Input Wire Meaning Occurrence Element)
    (input : Input) : Prop :=
  f.filtering.elements.flow.inScope input ∧ f.filtering.elements.received input ∧
    ∃ wire, f.filtering.IncompleteAt input wire ∧ ∃ occurrence element, f.Remains input wire occurrence element

theorem incompleteInstances_imply_incompleteFiltering
    {f : FilteringInstances Input Wire Meaning Occurrence Element} {input : Input}
    (h : IncompleteInstanceFiltering f input) : IncompleteSpecialElementFiltering f.filtering input := by
  rcases h with ⟨scope, received, wire, incomplete, _⟩
  exact ⟨scope, received, wire, incomplete⟩

end CWE
