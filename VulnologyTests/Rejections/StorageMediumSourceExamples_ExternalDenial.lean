import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumSourceExamples.ExternalDenial

namespace VulnologyTests.Rejections.StorageMediumSourceExamples_ExternalDenial

-- storage-medium-overclaim-native-absence-implies-effective-access
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ critical, InsecureSensitiveStorage (accessModel externalDenialAdmission critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in by
  intros
  simp only [external_denial_prevents_922_despite_native_acl_absence]

end VulnologyTests.Rejections.StorageMediumSourceExamples_ExternalDenial
