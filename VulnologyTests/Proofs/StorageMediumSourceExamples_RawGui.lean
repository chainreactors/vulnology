import Vulnology.CWE.StorageMediumSourceExamples.RawGui

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_RawGui

theorem storage_medium_raw_gui : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, CleartextSensitiveGUIStorage (mediaModel rawGUIAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in rawGUI_is_317

end VulnologyTests.Proofs.StorageMediumSourceExamples_RawGui
