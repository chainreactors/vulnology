import Vulnology.CWE.StorageMediumStages.SealedImage

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sealedImageState : StorageMediumRuntime.State := StorageMediumStages.sealedImage_value.state.toOption.get (by rfl)
def sealedImageAdmission : Admitted sealedImage .executable :=
  Admitted.ofIndices sealedImage .executable sealedImageState (by rw [StorageMediumStages.sealedImage_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem sealedImage_is_not_318 (other : MediaRoles) (critical : Nat → Prop) :
    ¬ CleartextSensitiveExecutableStorage (mediaModel sealedImageAdmission other critical) () :=
  sealed_carrier_excludes_all_cleartext_media sealedImageAdmission other critical 50 7 (by rfl) _

end CWE.StorageMediumExamples
