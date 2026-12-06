import Vulnology.CWE.StorageMediumStages.NativePresent

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def nativePresentState : StorageMediumRuntime.State := StorageMediumStages.nativePresent_value.state.toOption.get (by rfl)
def nativePresentAdmission : Admitted nativePresent .nativeACL :=
  Admitted.ofIndices nativePresent .nativeACL nativePresentState (by rw [StorageMediumStages.nativePresent_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

def nativePresentModelAdmission : NativeAdmitted nativePresent := {
  toAdmitted := nativePresentAdmission
  mechanism := ⟨50,.filesystem,some true⟩
  native := rfl }

theorem native_acl_present_is_not_921 (critical : Nat → Prop) :
    ¬ SensitiveStorageWithoutBuiltInAccessControl (nativeModel nativePresentModelAdmission critical) () := by
  rintro ⟨_,_,_,_,_,nativeAbsent⟩
  have impossible : (some true : Option Bool) = some false := nativeAbsent
  contradiction

end CWE.StorageMediumExamples
