import Vulnology.CWE.StorageMediumSourceExamples.RawRegistry

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_RawRegistry

theorem storage_medium_raw_registry : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, CleartextSensitiveRegistryStorage (mediaModel rawRegistryAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in rawRegistry_is_314

end VulnologyTests.Proofs.StorageMediumSourceExamples_RawRegistry
