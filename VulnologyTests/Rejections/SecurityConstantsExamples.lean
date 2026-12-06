import VulnologyTests.Assert
import VulnologyExamples.SecurityConstantsExamples

namespace VulnologyTests.Rejections.SecurityConstantsExamples

-- 547-symbolic-is-hard-coded-overclaim
expect_proof_error
example : (
CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.namedRole] CWE.SecurityConstants.Examples.critical
) :=
by decide

-- 547-same-value-implies-criticality-overclaim
expect_proof_error
example : (
CWE.UseOfHardCodedSecurityRelevantConstants [CWE.SecurityConstants.Examples.displayRole] CWE.SecurityConstants.Examples.critical
) :=
by decide

end VulnologyTests.Rejections.SecurityConstantsExamples
