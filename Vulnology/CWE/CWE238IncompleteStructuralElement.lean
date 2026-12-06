import Vulnology.Mod.StructuralHandling
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.CWE239IncompleteElement

/-! CWE-238, Variant. A particular actual structural element lacks required
components and the same processing result deviates from handling intent. -/
namespace CWE

abbrev ImproperIncompleteStructuralElementHandling
    (m : StructuralElementCompleteness Input Wire Meaning Element) (input : Input) : Prop :=
  m.elements.observed.Failure m.Missing input

theorem incompleteStructuralElementHandling_implies_failureToHandleIncompleteElement
    {m : StructuralElementCompleteness Input Wire Meaning Element} {input}
    (h : ImproperIncompleteStructuralElementHandling m input) : FailureToHandleIncompleteElement m.elements input := by
  rcases h with ⟨scope, received, wire, outcome, elements, produced, interpreted, observed,
    ⟨element, member, _, missing⟩, changed⟩
  exact ⟨scope, received, wire, outcome, elements, produced, interpreted, observed,
    ⟨element, member, missing⟩, changed⟩

theorem incompleteStructuralElementHandling_implies_improperStructuralElementHandling
    {m : StructuralElementCompleteness Input Wire Meaning Element} {input}
    (h : ImproperIncompleteStructuralElementHandling m input) :
    ImproperStructuralElementHandling m.structuralHandling input := by
  rcases h with ⟨scope, received, wire, outcome, elements, produced, interpreted, observed,
    ⟨element, member, structural, _⟩, changed⟩
  exact ⟨scope, received, wire, outcome, elements, produced, interpreted, observed,
    ⟨element, member, structural⟩, changed⟩

end CWE
