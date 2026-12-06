import Vulnology.CWE.SyntaxException

namespace VulnologyTests.Proofs.SyntaxException

theorem case_228_to_703_malformed_wire_is_an_unusual_condition : (
open CWE in ∀ {I W M : Type} (s : SyntaxHandling I W M) (unusual anticipated : I → W → Prop) i,
  ImproperSyntacticStructureHandling s i →
  (∀ w, s.flow.produced i w → ¬ s.wellFormed i w → unusual i w) →
  ImproperExceptionalConditionManagement (s.management unusual anticipated) i
) :=
open CWE in fun _ _ _ _ bad classify => SyntaxHandling.improperSyntax_implies_exceptionalManagementFailure bad classify

end VulnologyTests.Proofs.SyntaxException
