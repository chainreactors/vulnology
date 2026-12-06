import Vulnology.CWE.StorageMediumStages.NativeCheck

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def nativeAbsentState : StorageMediumRuntime.State := StorageMediumStages.nativeAbsent_value.state.toOption.get (by rfl)
def nativeAbsentAdmission : Admitted nativeAbsent .nativeACL :=
  Admitted.ofIndices nativeAbsent .nativeACL nativeAbsentState (by rw [StorageMediumStages.nativeAbsent_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

def nativeAbsentModelAdmission : NativeAdmitted nativeAbsent := {
  toAdmitted := nativeAbsentAdmission
  mechanism := ⟨50,.filesystem,some false⟩
  native := rfl }
theorem no_native_acl_is_921_even_when_sealed_and_externally_denied (critical : Nat → Prop) :
    SensitiveStorageWithoutBuiltInAccessControl (nativeModel nativeAbsentModelAdmission critical) () := by
  refine ⟨nativeAbsentAdmission.storage.carrier,nativeAbsentAdmission.storage.resource,?_,rfl,Or.inl rfl,rfl⟩
  exact (handling_present_iff nativeAbsentAdmission (classified nativeAbsent.context) critical _ _).mpr ⟨rfl,rfl⟩

end CWE.StorageMediumExamples
