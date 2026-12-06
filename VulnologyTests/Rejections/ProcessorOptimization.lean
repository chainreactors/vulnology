import VulnologyTests.Assert
import Vulnology.CWE.ProcessorOptimization

namespace VulnologyTests.Rejections.ProcessorOptimization

-- 1037-fenced-overclaim
expect_proof_error
example : (
open CWE CWE.ProcessorOptimization in (⟨true,true,true,true⟩ : Sample).finding
) :=
by decide

end VulnologyTests.Rejections.ProcessorOptimization
