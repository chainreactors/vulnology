import VulnologyTests.Assert
import VulnologyExamples.CredentialAcquisitionExamples

namespace VulnologyTests.Rejections.CredentialAcquisitionExamples

-- credentials-guessing-safety-overclaim
expect_proof_error
example : (
open CWE CWE.CredentialAcquisitionProtocol CWE.CredentialAcquisitionExamples in ¬ UseOfWeakCredentials model context
) :=
CWE.CredentialAcquisitionExamples.insufficient_budget

end VulnologyTests.Rejections.CredentialAcquisitionExamples
