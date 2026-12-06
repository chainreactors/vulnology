import VulnologyTests.Assert
import Vulnology.CWE.PromptConstruction

namespace VulnologyTests.Rejections.PromptConstruction

-- 1427-separated-overclaim
expect_proof_error
example : (
open CWE CWE.PromptConstruction in separated.finding
) :=
by decide

end VulnologyTests.Rejections.PromptConstruction
