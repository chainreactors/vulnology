import Vulnology.Mod.TypeHandling

namespace VulnologyTests.Proofs.TypeHandling

theorem case_241_to_228_refinement : (
open CWE in ∀ {Input Wire Meaning Element Tag : Type} {m : ElementTypeHandling Input Wire Meaning Element Tag} {input}
    (h : ImproperUnexpectedDataTypeHandling m input),
  ImproperSyntacticStructureHandling (m.observed.syntaxHandling m.Unexpected) input
) :=
@CWE.unexpectedDataTypeHandling_implies_improperSyntacticStructureHandling

end VulnologyTests.Proofs.TypeHandling
