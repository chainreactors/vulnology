import Vulnology.CWE.StorageMediumSourceExamples.ExternalDenial

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_ExternalDenial

theorem storage_medium_external_denial : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ critical, ¬ InsecureSensitiveStorage (accessModel externalDenialAdmission critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in external_denial_prevents_922_despite_native_acl_absence

end VulnologyTests.Proofs.StorageMediumSourceExamples_ExternalDenial
