import Vulnology.CWE.HandlingObservation
import Vulnology.CWE.StructuralHandling

/-! CWE-237, Base. Actual handling of received input related to a complex
structure deviates from approved intent. Correct rejection is permitted. -/
namespace CWE

abbrev ImproperStructuralElementHandling (m : StructuralHandling Input Wire Meaning Element) (input : Input) : Prop :=
  m.observed.Failure m.related input

theorem structuralElementHandling_with_invalidity_binding_implies_improperSyntacticStructureHandling
    {m : StructuralHandling Input Wire Meaning Element} {input} {wellFormed}
    (h : ImproperStructuralElementHandling m input)
    (invalid : ∀ wire outcome elements, m.observed.flow.produced input wire →
      m.observed.flow.interpret wire outcome → m.observed.observes input wire outcome elements →
        m.related input elements → ¬ wellFormed input wire) :
    ImproperSyntacticStructureHandling (m.syntaxHandling wellFormed) input := by
  rcases h with ⟨scope, received, wire, outcome, elements, produced, interpreted, observed, related, changed⟩
  exact ⟨scope, received, wire, outcome, produced, interpreted,
    invalid wire outcome elements produced interpreted observed related, changed⟩

end CWE
