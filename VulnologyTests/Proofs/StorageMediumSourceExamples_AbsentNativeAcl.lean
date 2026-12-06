import Vulnology.CWE.StorageMediumSourceExamples.AbsentNativeAcl

namespace VulnologyTests.Proofs.StorageMediumSourceExamples_AbsentNativeAcl

theorem storage_medium_absent_native_acl : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ critical, SensitiveStorageWithoutBuiltInAccessControl (nativeModel nativeAbsentModelAdmission critical) ()
) :=
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in no_native_acl_is_921_even_when_sealed_and_externally_denied

theorem case_921_external_read_and_write_controls_can_protect_same_storage : (
open CWE CWE.StorageMediumRuntime CWE.StorageMediumExamples in ∀ (critical : Nat → Prop),
  let mechanisms := nativeModel nativeAbsentModelAdmission critical
  let denied : DataDisclosure Unit _ _ _ _ Nat :=
    ⟨mechanisms.handling, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩
  let access : StorageAccessControl Unit _ _ _ _ Nat := ⟨denied, fun _ _ => False, fun _ _ => False⟩
  SensitiveStorageWithoutBuiltInAccessControl mechanisms () ∧ ¬ InsecureSensitiveStorage access ()
) :=
open CWE CWE.StorageMediumExamples in fun critical =>
  ⟨no_native_acl_is_921_even_when_sealed_and_externally_denied critical,
   protectedReads_and_authorizedWrites_exclude_insecureStorage
     (fun _ _ _ _ impossible _ => impossible) (fun _ _ _ _ impossible => impossible)⟩

end VulnologyTests.Proofs.StorageMediumSourceExamples_AbsentNativeAcl
