import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumSourceExamples.SealedRegistry

namespace VulnologyTests.Rejections.StorageMediumSourceExamples_SealedRegistry

-- storage-medium-sealed-registry-cleartext-overclaim
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, CleartextSensitiveRegistryStorage (mediaModel sealedRegistryAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in by
  intros
  simp only [sealedRegistry_is_not_314]

end VulnologyTests.Rejections.StorageMediumSourceExamples_SealedRegistry
