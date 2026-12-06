import Vulnology.CWE.StorageMediumSourceExamples.SealedExecutable

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_SealedExecutable

theorem storage_medium_sealed_executable : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, ¬ CleartextSensitiveExecutableStorage (mediaModel sealedImageAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in sealedImage_is_not_318

end VulnologyTests.Proofs.StorageMediumSourceExamples_SealedExecutable
