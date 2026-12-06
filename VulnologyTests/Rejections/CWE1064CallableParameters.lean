import VulnologyTests.Assert
import Vulnology.CWE.CWE1064CallableParameters

namespace VulnologyTests.Rejections.CWE1064CallableParameters

-- 1064-reject-equal-as-excessive
expect_proof_error
example : (
CWE.InvokableControlElementWithExcessiveParameters 4 4
) :=
by decide

end VulnologyTests.Rejections.CWE1064CallableParameters
