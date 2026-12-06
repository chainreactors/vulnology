import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumSourceExamples.PresentNativeAcl

namespace VulnologyTests.Rejections.StorageMediumSourceExamples_PresentNativeAcl

-- storage-medium-present-native-acl-overclaim
expect_proof_error
example : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ critical, SensitiveStorageWithoutBuiltInAccessControl (nativeModel nativePresentModelAdmission critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in by
  intros
  simp only [native_acl_present_is_not_921]

end VulnologyTests.Rejections.StorageMediumSourceExamples_PresentNativeAcl
