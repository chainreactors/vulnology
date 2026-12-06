import VulnologyTests.Assert
import Vulnology.CWE.HeaderScripting

namespace VulnologyTests.Rejections.HeaderScripting

-- 644-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.HeaderScripting in Violation (⟨true,true,false,true⟩ : Sample).model ()
) :=
by decide

-- 644-no-reader-overclaim
expect_proof_error
example : (
open CWE CWE.HeaderScripting in Violation (⟨true,true,true,false⟩ : Sample).model ()
) :=
by decide

end VulnologyTests.Rejections.HeaderScripting
