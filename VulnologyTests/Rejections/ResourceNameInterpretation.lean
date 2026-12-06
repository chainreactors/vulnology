import VulnologyTests.Assert
import Vulnology.CWE.ResourceNameInterpretation

namespace VulnologyTests.Rejections.ResourceNameInterpretation

-- 99-lookup-proves-special-element
expect_proof_error
example : (
open CWE CWE.ResourceNaming.Examples in DownstreamInjection (consumer false) ()
) :=
(CWE.ResourceNaming.Examples.interpreted true rfl).2

end VulnologyTests.Rejections.ResourceNameInterpretation
