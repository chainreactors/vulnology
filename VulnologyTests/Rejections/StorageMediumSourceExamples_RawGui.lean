import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumSourceExamples.RawGui

namespace VulnologyTests.Rejections.StorageMediumSourceExamples_RawGui

-- storage-medium-overclaim-gui-mask-clears-real-storage
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, ¬ CleartextSensitiveGUIStorage (mediaModel rawGUIAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in by intro other critical; exact rawGUI_is_317 other critical

end VulnologyTests.Rejections.StorageMediumSourceExamples_RawGui
