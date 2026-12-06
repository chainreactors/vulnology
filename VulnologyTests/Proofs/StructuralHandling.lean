import Vulnology.Mod.StructuralHandling

namespace VulnologyTests.Proofs.StructuralHandling

theorem case_237_to_228_refinement : (
open CWE in ∀ {Input Wire Meaning Element : Type} {m : StructuralHandling Input Wire Meaning Element} {input} {wellFormed}
    (h : ImproperStructuralElementHandling m input)
    (invalid : ∀ wire outcome elements, m.observed.flow.produced input wire →
      m.observed.flow.interpret wire outcome → m.observed.observes input wire outcome elements →
        m.related input elements → ¬ wellFormed input wire),
  ImproperSyntacticStructureHandling (m.syntaxHandling wellFormed) input
) :=
@CWE.structuralElementHandling_with_invalidity_binding_implies_improperSyntacticStructureHandling

end VulnologyTests.Proofs.StructuralHandling
