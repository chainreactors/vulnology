import VulnologyTests.Assert
import Vulnology.Mod.ResourceNames

namespace VulnologyTests.Rejections.ResourceNames

-- 641-constructed-name-proves-use
expect_proof_error
example : (
open CWE CWE.ResourceNaming.Examples in ImproperControlOfResourceIdentifiers (names false true none none) ()
) :=
CWE.ResourceNaming.Examples.possible_outside.2

end VulnologyTests.Rejections.ResourceNames
