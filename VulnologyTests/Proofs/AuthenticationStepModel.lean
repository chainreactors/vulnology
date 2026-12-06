import Vulnology.CWE.AuthenticationStepModel

namespace VulnologyTests.Proofs.AuthenticationStepModel

theorem case_304_to_303_refinement : (
open CWE in ∀ {Context : Type}
  {Input : Type} {Output : Type} {Step : Type} {Assurance : Type}
  {m : AuthenticationSteps Context Input Output Step Assurance} {context : Context},
  MissingCriticalAuthenticationStep m context →
    m.algorithm.required context →
      (∀ (input : Input) (step : Step),
          m.algorithm.inputAllowed context input →
            m.requiredStep context step →
              ¬m.performed context input step → m.restored context input step = m.algorithm.reference context input) →
        IncorrectAuthenticationAlgorithm m.algorithm context
) :=
@CWE.missingCriticalStep_with_reference_implies_incorrectAuthenticationAlgorithm

end VulnologyTests.Proofs.AuthenticationStepModel
