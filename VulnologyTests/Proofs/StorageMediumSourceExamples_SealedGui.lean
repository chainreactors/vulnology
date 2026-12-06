import Vulnology.CWE.StorageMediumSourceExamples.SealedGui

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_SealedGui

theorem storage_medium_sealed_gui : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, ¬ CleartextSensitiveGUIStorage (mediaModel sealedGUIAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in sealedGUI_is_not_317

end VulnologyTests.Proofs.StorageMediumSourceExamples_SealedGui
