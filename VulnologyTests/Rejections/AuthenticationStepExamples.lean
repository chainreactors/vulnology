import VulnologyTests.Assert
import VulnologyExamples.AuthenticationStepExamples

namespace VulnologyTests.Rejections.AuthenticationStepExamples

-- authentication-step-omission-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in ¬ MissingCriticalAuthenticationStep (technique AuthenticationStepExamples.omitChallenge) ()
) :=
CWE.AuthenticationStepExamples.repaired_excludes_missing_step

-- authentication-step-rejection-as-omission-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in MissingCriticalAuthenticationStep (technique AuthenticationStepExamples.rejectAll) ()
) :=
CWE.AuthenticationStepExamples.omitted_challenge_is_304

-- authentication-step-optional-reference-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationStepProtocol CWE.AuthenticationStepExamples in IncorrectAuthenticationAlgorithm { algorithm AuthenticationStepExamples.omitChallenge with required := fun _ => False } ()
) :=
CWE.AuthenticationStepExamples.omitted_challenge_is_303

end VulnologyTests.Rejections.AuthenticationStepExamples
