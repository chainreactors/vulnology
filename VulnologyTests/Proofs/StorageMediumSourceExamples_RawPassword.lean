import Vulnology.CWE.StorageMediumSourceExamples.RawPassword

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_RawPassword

theorem storage_medium_raw_password : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ sensitive critical, PlaintextPasswordStorage (passwordModel rawPasswordAdmission sensitive critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in rawPassword_is_256

end VulnologyTests.Proofs.StorageMediumSourceExamples_RawPassword
