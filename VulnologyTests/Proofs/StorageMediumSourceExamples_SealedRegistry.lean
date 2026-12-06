import Vulnology.CWE.StorageMediumSourceExamples.SealedRegistry

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_SealedRegistry

theorem storage_medium_sealed_registry : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, ¬ CleartextSensitiveRegistryStorage (mediaModel sealedRegistryAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in sealedRegistry_is_not_314

end VulnologyTests.Proofs.StorageMediumSourceExamples_SealedRegistry
