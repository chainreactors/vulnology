import Vulnology.Mod.ElementCompleteness

namespace VulnologyTests.Proofs.ElementCompleteness

theorem case_238_to_237_refinement : (
open CWE in ∀ {Input Wire Meaning Element : Type} {m : StructuralElementCompleteness Input Wire Meaning Element} {input}
    (h : ImproperIncompleteStructuralElementHandling m input),
  ImproperStructuralElementHandling m.structuralHandling input
) :=
@CWE.incompleteStructuralElementHandling_implies_improperStructuralElementHandling

theorem case_239_to_237_refinement : (
open CWE in ∀ {Input Wire Meaning Element : Type} {m : ElementCompleteness Input Wire Meaning Element} {related input}
    (h : FailureToHandleIncompleteElement m input)
    (context : ∀ wire outcome elements, m.observed.flow.produced input wire →
      m.observed.flow.interpret wire outcome → m.observed.observes input wire outcome elements →
        m.Missing input elements → related input elements),
  ImproperStructuralElementHandling (m.structuralHandling related) input
) :=
@CWE.incompleteElementHandling_with_complex_context_implies_improperStructuralElementHandling

end VulnologyTests.Proofs.ElementCompleteness
