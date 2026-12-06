import Vulnology.Mod.StructuralConsistency

namespace VulnologyTests.Proofs.StructuralConsistency

theorem case_240_to_237_refinement : (
open CWE in ∀ {Input Wire Meaning Element : Type} {m : StructuralConsistency Input Wire Meaning Element} {input}
    (h : ImproperInconsistentStructuralElementHandling m input),
  ImproperStructuralElementHandling m.structuralHandling input
) :=
@CWE.inconsistentStructuralElementHandling_implies_improperStructuralElementHandling

theorem case_240_to_707_refinement : (
open CWE in ∀ {Input Wire Meaning Element : Type} {m : StructuralConsistency Input Wire Meaning Element} {input}
    (h : ImproperInconsistentStructuralElementHandling m input)
    (binding : ∀ outcome, m.observed.flow.SafeResult input outcome → m.observed.intended input outcome),
  ImproperNeutralization m.observed.flow input
) :=
@CWE.inconsistentStructuralElementHandling_with_safety_binding_implies_improperNeutralization

end VulnologyTests.Proofs.StructuralConsistency
