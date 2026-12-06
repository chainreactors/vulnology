import VulnologyTests.Assert
import Vulnology.CWE.ProcessLaunch

namespace VulnologyTests.Rejections.ProcessLaunch

-- 114-pinned-overclaim
expect_proof_error
example : (
open CWE CWE.ProcessLaunch in pinned.finding
) :=
by decide

end VulnologyTests.Rejections.ProcessLaunch
