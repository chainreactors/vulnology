import Vulnology.CWE.StorageMediumSourceExamples.SealedUnauthorizedErase

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_SealedUnauthorizedErase

theorem storage_medium_sealed_unauthorized_erase : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ critical, InsecureSensitiveStorage (accessModel unauthorizedEraseAdmission critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in sealed_unauthorized_erase_is_922

end VulnologyTests.Proofs.StorageMediumSourceExamples_SealedUnauthorizedErase
