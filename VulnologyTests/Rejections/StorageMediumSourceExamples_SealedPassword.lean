import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumSourceExamples.SealedPassword

namespace VulnologyTests.Rejections.StorageMediumSourceExamples_SealedPassword

-- storage-medium-overclaim-sealed-password-is-plaintext
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ sensitive critical, PlaintextPasswordStorage (passwordModel sealedPasswordAdmission sensitive critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in by
  intros
  simp only [sealed_password_is_not_256]

end VulnologyTests.Rejections.StorageMediumSourceExamples_SealedPassword
