import Vulnology.CWE.StorageMediumSourceExamples.RawMemory

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_RawMemory

theorem storage_medium_raw_memory : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, CleartextSensitiveMemoryStorage (mediaModel rawMemoryAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in rawMemory_is_316

end VulnologyTests.Proofs.StorageMediumSourceExamples_RawMemory
