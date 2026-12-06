import Vulnology.CWE.StorageMediumStages.RawImage

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rawImageState : StorageMediumRuntime.State := StorageMediumStages.rawImage_value.state.toOption.get (by rfl)
def rawImageAdmission : Admitted rawImage .executable :=
  Admitted.ofIndices rawImage .executable rawImageState (by rw [StorageMediumStages.rawImage_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem rawImage_is_318 (other : MediaRoles) (critical : Nat → Prop) :
    CleartextSensitiveExecutableStorage (mediaModel rawImageAdmission other critical) () := by
  refine ⟨rfl,rawImageAdmission.storage.resource,?_,⟨rfl,rawImageAdmission.checked.image.get (by rfl),rfl,rfl⟩⟩
  exact (storedCleartext_iff rawImageAdmission (classified rawImage.context) critical _).mpr ⟨rfl,True.intro⟩

end CWE.StorageMediumExamples
