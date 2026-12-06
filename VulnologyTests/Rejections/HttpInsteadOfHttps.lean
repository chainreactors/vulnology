import VulnologyTests.Assert
import Vulnology.CWE.HttpInsteadOfHttps

namespace VulnologyTests.Rejections.HttpInsteadOfHttps

-- 1428-denied-claim
expect_proof_error
example : (
open CWE CWE.WebProtocolChoice in
¬ UseOfHTTPInsteadOfHTTPS (one true false true) ()
) :=
CWE.WebProtocolChoice.public_without_319.1

end VulnologyTests.Rejections.HttpInsteadOfHttps
