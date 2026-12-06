import Vulnology.CWE.StorageMediumSourceExamples.SealedMemory

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_SealedMemory

theorem storage_medium_sealed_memory : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, ¬ CleartextSensitiveMemoryStorage (mediaModel sealedMemoryAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in sealedMemory_is_not_316

end VulnologyTests.Proofs.StorageMediumSourceExamples_SealedMemory
