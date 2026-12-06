import Vulnology.Mod.StructuralHandling
import Vulnology.CWE.OccurrenceBounds
import Vulnology.CWE.ElementCompleteness

/-! CWE-239, Variant. A particular received element is not fully specified and
actual handling is incorrect. Complex-structure context needs its own binding. -/
namespace CWE

abbrev FailureToHandleIncompleteElement (m : ElementCompleteness Input Wire Meaning Element) (input : Input) : Prop :=
  m.observed.Failure m.Missing input

theorem incompleteElementHandling_implies_improperSyntacticStructureHandling
    {m : ElementCompleteness Input Wire Meaning Element} {input} (h : FailureToHandleIncompleteElement m input) :
    ImproperSyntacticStructureHandling (m.observed.syntaxHandling m.Missing) input :=
  handlingObservationFailure_implies_improperSyntacticStructureHandling h

theorem incompleteElementHandling_with_complex_context_implies_improperStructuralElementHandling
    {m : ElementCompleteness Input Wire Meaning Element} {related input}
    (h : FailureToHandleIncompleteElement m input)
    (context : ∀ wire outcome elements, m.observed.flow.produced input wire →
      m.observed.flow.interpret wire outcome → m.observed.observes input wire outcome elements →
        m.Missing input elements → related input elements) :
    ImproperStructuralElementHandling (m.structuralHandling related) input := by
  rcases h with ⟨scope, received, wire, outcome, elements, produced, interpreted, observed, missing, changed⟩
  exact ⟨scope, received, wire, outcome, elements, produced, interpreted, observed,
    context wire outcome elements produced interpreted observed missing, changed⟩

end CWE
