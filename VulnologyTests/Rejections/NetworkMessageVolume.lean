import VulnologyTests.Assert
import Vulnology.CWE.NetworkMessageVolume

namespace VulnologyTests.Rejections.NetworkMessageVolume

-- 406-cross-actor-overclaim
expect_proof_error
example : (
open CWE CWE.NetworkTrafficBudget in
InsufficientControlOfNetworkMessageVolume exampleWindow false ()
) :=
CWE.NetworkTrafficBudget.joint_volume

end VulnologyTests.Rejections.NetworkMessageVolume
