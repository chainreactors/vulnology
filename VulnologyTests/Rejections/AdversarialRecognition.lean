import VulnologyTests.Assert
import Vulnology.CWE.AdversarialRecognition

namespace VulnologyTests.Rejections.AdversarialRecognition

-- 1039-escalated-overclaim
expect_proof_error
example : (
open CWE CWE.AdversarialRecognition in escalated.finding
) :=
by decide

end VulnologyTests.Rejections.AdversarialRecognition
