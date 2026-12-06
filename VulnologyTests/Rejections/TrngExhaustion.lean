import VulnologyTests.Assert
import Vulnology.CWE.TrngExhaustion

namespace VulnologyTests.Rejections.TrngExhaustion

-- 333-refusal-overclaim
expect_proof_error
example : (
open CWE CWE.TRNGExhaustion in (⟨true,true,none⟩ : Sample).finding
) :=
by decide

end VulnologyTests.Rejections.TrngExhaustion
