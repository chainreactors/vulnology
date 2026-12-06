import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumSourceExamples.SealedFile

namespace VulnologyTests.Rejections.StorageMediumSourceExamples_SealedFile

-- storage-medium-sealed-file-cleartext-overclaim
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ other critical, CleartextSensitiveFileOrDiskStorage (mediaModel sealedFileAdmission other critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in by
  intros
  simp only [sealedFile_is_not_313]

end VulnologyTests.Rejections.StorageMediumSourceExamples_SealedFile
