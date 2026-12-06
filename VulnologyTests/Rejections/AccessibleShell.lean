import VulnologyTests.Assert
import Vulnology.CWE.AccessibleShell

namespace VulnologyTests.Rejections.AccessibleShell

-- 553-fixed-overclaim
expect_proof_error
example : (
open CWE CWE.AccessibleShell in fixedScript.finding
) :=
by decide

end VulnologyTests.Rejections.AccessibleShell
