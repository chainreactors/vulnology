import Vulnology.Mod.ExceptionalHandling

namespace VulnologyTests.Proofs.ExceptionalHandling

theorem case_755_to_703_refinement : (
open CWE in ∀ {Site : Type} {Condition : Type}
  {Response : Type} {m : ExceptionalConditionManagement Site Condition Response} {site : Site},
  ImproperExceptionalConditionHandling m.handling site → ImproperExceptionalConditionManagement m site
) :=
@CWE.improperExceptionalHandling_implies_improperExceptionalManagement

theorem case_390_to_755_refinement : (
open CWE in ∀ {Site : Type} {Condition : Type}
  {Response : Type} {m : DetectedErrorHandling Site Condition Response} {site : Site},
  DetectedErrorWithoutAction m site →
    (∀ (condition : Condition),
        m.handling.holds site condition → m.isError site condition → m.handling.unusual site condition) →
      ImproperExceptionalConditionHandling m.handling site
) :=
@CWE.detectedErrorWithoutAction_implies_exceptionalHandlingFailure

end VulnologyTests.Proofs.ExceptionalHandling
