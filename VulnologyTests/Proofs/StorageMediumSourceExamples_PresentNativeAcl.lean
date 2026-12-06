import Vulnology.CWE.StorageMediumSourceExamples.PresentNativeAcl

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_PresentNativeAcl

theorem storage_medium_present_native_acl : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ critical, ¬ SensitiveStorageWithoutBuiltInAccessControl (nativeModel nativePresentModelAdmission critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in native_acl_present_is_not_921

end VulnologyTests.Proofs.StorageMediumSourceExamples_PresentNativeAcl
