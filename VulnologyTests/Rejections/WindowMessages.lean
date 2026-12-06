import VulnologyTests.Assert
import Vulnology.CWE.WindowMessages

namespace VulnologyTests.Rejections.WindowMessages

-- 422-verified-overclaim
expect_proof_error
example : (
open CWE CWE.WindowMessages in (⟨true,true,true,true,true⟩ : Sample).finding
) :=
by decide

end VulnologyTests.Rejections.WindowMessages
