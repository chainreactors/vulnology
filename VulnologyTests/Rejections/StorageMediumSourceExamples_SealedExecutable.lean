import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumSourceExamples.SealedExecutable

namespace VulnologyTests.Rejections.StorageMediumSourceExamples_SealedExecutable

-- storage-medium-sealed-executable-cleartext-overclaim
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, CleartextSensitiveExecutableStorage (mediaModel sealedImageAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in by
  intros
  simp only [sealedImage_is_not_318]

end VulnologyTests.Rejections.StorageMediumSourceExamples_SealedExecutable
