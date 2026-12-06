import Vulnology.CWE.StorageMediumStages.SealedMemory

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sealedMemoryState : StorageMediumRuntime.State := StorageMediumStages.sealedMemory_value.state.toOption.get (by rfl)
def sealedMemoryAdmission : Admitted sealedMemory .memory :=
  Admitted.ofIndices sealedMemory .memory sealedMemoryState (by rw [StorageMediumStages.sealedMemory_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem sealedMemory_is_not_316 (other : MediaRoles) (critical : Nat → Prop) :
    ¬ CleartextSensitiveMemoryStorage (mediaModel sealedMemoryAdmission other critical) () :=
  sealed_carrier_excludes_all_cleartext_media sealedMemoryAdmission other critical 50 7 (by rfl) _

end CWE.StorageMediumExamples
