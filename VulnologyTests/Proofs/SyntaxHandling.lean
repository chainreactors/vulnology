import Vulnology.Mod.SyntaxHandling

namespace VulnologyTests.Proofs.SyntaxHandling

theorem case_228_to_707_refinement : (
open CWE in ∀ {Input Wire Meaning : Type} {m : SyntaxHandling Input Wire Meaning} {input}
    (h : ImproperSyntacticStructureHandling m input)
    (binding : ∀ outcome, m.flow.SafeResult input outcome → m.intended input outcome),
  ImproperNeutralization m.flow input
) :=
@CWE.syntacticStructureHandling_with_safety_binding_implies_improperNeutralization

end VulnologyTests.Proofs.SyntaxHandling
