import VulnologyTests.Assert
import Vulnology.CWE.CWE1080ExcessiveSourceLines

namespace VulnologyTests.Rejections.CWE1080ExcessiveSourceLines

-- 1080-reject-approved-equality-as-excess
expect_proof_error
example : (
CWE.SourceCodeFileWithExcessiveLines ⟨4, [1, 3, 4]⟩ 3
) :=
by decide

end VulnologyTests.Rejections.CWE1080ExcessiveSourceLines
