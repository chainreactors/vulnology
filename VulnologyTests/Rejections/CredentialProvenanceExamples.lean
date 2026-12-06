import VulnologyTests.Assert
import VulnologyExamples.CredentialProvenanceExamples

namespace VulnologyTests.Rejections.CredentialProvenanceExamples

-- credentials-unchecked-hard-safety
expect_proof_error
example : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfHardCodedCredentials (hardCoded unchecked) (inbound embeddedPassword)
) :=
CWE.CredentialProvenanceExamples.repaired_all_no_hard _ _

-- credentials-unchecked-default-safety
expect_proof_error
example : (
open CWE CWE.CredentialProvisionProtocol CWE.CredentialProvenanceExamples in ¬ UseOfDefaultCredentials (defaults unchecked registry registryKnown) (inbound factoryPassword)
) :=
CWE.CredentialProvenanceExamples.repaired_all_no_default _ _ _

-- credentials-unknown-registry-model-overclaim
expect_proof_error
example : (
False
) :=
CWE.CredentialProvenanceExamples.unavailable_not_complete
  CWE.CredentialProvenanceExamples.registryKnown

end VulnologyTests.Rejections.CredentialProvenanceExamples
