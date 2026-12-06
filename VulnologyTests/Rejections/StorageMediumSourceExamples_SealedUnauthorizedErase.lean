import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumSourceExamples.SealedUnauthorizedErase

namespace VulnologyTests.Rejections.StorageMediumSourceExamples_SealedUnauthorizedErase

-- storage-medium-overclaim-ciphertext-stops-erase
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ critical, ¬ InsecureSensitiveStorage (accessModel unauthorizedEraseAdmission critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in by intro critical; exact sealed_unauthorized_erase_is_922 critical

end VulnologyTests.Rejections.StorageMediumSourceExamples_SealedUnauthorizedErase
