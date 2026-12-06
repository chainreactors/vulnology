import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE794PartialMultipleInstanceFiltering

/-! CWE-793, Variant. Exactly one instance of a special element is filtered,
while another original instance of that same element survives. -/
namespace CWE

abbrev OnlyOneInstanceFiltered (f : FilteringInstances Input Wire Meaning Occurrence Element)
    (input : Input) : Prop :=
  f.filtering.elements.flow.inScope input ∧ f.filtering.elements.received input ∧
    ∃ wire, f.filtering.IncompleteAt input wire ∧ ∃ element removed,
      f.Removed input wire removed element ∧ (∃ kept, f.Remains input wire kept element) ∧
        ∀ other, f.Removed input wire other element → other = removed

theorem onlyOneFiltered_implies_partialMultipleInstances
    {f : FilteringInstances Input Wire Meaning Occurrence Element} {input : Input}
    (h : OnlyOneInstanceFiltered f input) : PartialMultipleInstanceFiltering f input := by
  rcases h with ⟨scope, received, wire, incomplete, element, removed, gone, ⟨kept, left⟩, _⟩
  exact ⟨scope, received, wire, incomplete, element, removed, kept, gone, left⟩

end CWE
