import VulnologyTests.Assert
import Vulnology.CWE.ServerInclude

namespace VulnologyTests.Rejections.ServerInclude

-- 97-escaped-overclaim
expect_proof_error
example : (
open CWE CWE.ServerInclude in (⟨true,false,true,true,true⟩ : Sample).finding
) :=
by decide

-- 97-unparsed-overclaim
expect_proof_error
example : (
open CWE CWE.ServerInclude in unparsed.finding
) :=
by decide

end VulnologyTests.Rejections.ServerInclude
