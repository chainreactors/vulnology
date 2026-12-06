import VulnologyTests.Assert
import Vulnology.CWE.CWE1071EmptyCodeBlock

namespace VulnologyTests.Rejections.CWE1071EmptyCodeBlock

-- 1071-reject-missing-function-as-empty-block
expect_proof_error
example : (
CWE.EmptyCodeBlock none
) :=
by decide

end VulnologyTests.Rejections.CWE1071EmptyCodeBlock
