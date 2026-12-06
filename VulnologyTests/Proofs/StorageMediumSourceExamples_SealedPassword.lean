import Vulnology.CWE.StorageMediumSourceExamples.SealedPassword

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_SealedPassword

theorem storage_medium_sealed_password : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ sensitive critical, ¬ PlaintextPasswordStorage (passwordModel sealedPasswordAdmission sensitive critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in sealed_password_is_not_256

end VulnologyTests.Proofs.StorageMediumSourceExamples_SealedPassword
