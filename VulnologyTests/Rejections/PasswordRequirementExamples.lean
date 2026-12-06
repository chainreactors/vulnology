import VulnologyTests.Assert
import VulnologyExamples.PasswordRequirementExamples

namespace VulnologyTests.Rejections.PasswordRequirementExamples

-- passwords-length-only-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in ¬ WeakPasswordRequirements (model lengthOnly) policy
) :=
CWE.PasswordRequirementExamples.all_policies_enforced _

end VulnologyTests.Rejections.PasswordRequirementExamples
