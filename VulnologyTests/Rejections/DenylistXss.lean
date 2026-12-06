import VulnologyTests.Assert
import Vulnology.CWE.DenylistXss

namespace VulnologyTests.Rejections.DenylistXss

-- 692-escaped-overclaim
expect_proof_error
example : (
open CWE CWE.DenylistXSS in escaped.finding
) :=
by decide

-- 692-listed-overclaim
expect_proof_error
example : (
open CWE CWE.DenylistXSS in ({ active with listed := true } : Sample).finding
) :=
by decide

end VulnologyTests.Rejections.DenylistXss
