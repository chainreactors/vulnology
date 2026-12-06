import Vulnology.CWE.StorageMediumStages.SealedRegistry

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sealedRegistryState : StorageMediumRuntime.State := StorageMediumStages.sealedRegistry_value.state.toOption.get (by rfl)
def sealedRegistryAdmission : Admitted sealedRegistry .registry :=
  Admitted.ofIndices sealedRegistry .registry sealedRegistryState (by rw [StorageMediumStages.sealedRegistry_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨2,by decide⟩ (by rfl) (by rfl)

theorem sealedRegistry_is_not_314 (other : MediaRoles) (critical : Nat → Prop) :
    ¬ CleartextSensitiveRegistryStorage (mediaModel sealedRegistryAdmission other critical) () :=
  sealed_carrier_excludes_all_cleartext_media sealedRegistryAdmission other critical 50 7 (by rfl) _

end CWE.StorageMediumExamples
