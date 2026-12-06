import VulnologyTests.Assert
import VulnologyExamples.AuthenticationAttemptExamples

namespace VulnologyTests.Rejections.AuthenticationAttemptExamples

-- attempts-unrestricted-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in ¬ ImproperAuthenticationAttemptRestriction (restriction policy (excess unrestricted)) probe
) :=
CWE.AuthenticationAttemptExamples.repaired_no_excess

-- attempts-missing-verifier-default-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationAttemptProtocol CWE.AuthenticationAttemptExamples in (repaired policy (fun _ : Bool => none) initial deny).events.head? = some ⟨7, 10, .failed⟩
) :=
by rfl

end VulnologyTests.Rejections.AuthenticationAttemptExamples
