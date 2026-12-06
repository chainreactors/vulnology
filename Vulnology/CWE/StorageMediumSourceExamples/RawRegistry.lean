import Vulnology.CWE.StorageMediumStages.RawRegistry

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rawRegistryState : StorageMediumRuntime.State := StorageMediumStages.rawRegistry_value.state.toOption.get (by rfl)
def rawRegistryAdmission : Admitted rawRegistry .registry :=
  Admitted.ofIndices rawRegistry .registry rawRegistryState (by rw [StorageMediumStages.rawRegistry_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨2,by decide⟩ (by rfl) (by rfl)

theorem rawRegistry_is_314 (other : MediaRoles) (critical : Nat → Prop) :
    CleartextSensitiveRegistryStorage (mediaModel rawRegistryAdmission other critical) () := by
  refine ⟨rfl,rawRegistryAdmission.storage.resource,?_,⟨rfl,rfl⟩⟩
  exact (storedCleartext_iff rawRegistryAdmission (classified rawRegistry.context) critical _).mpr ⟨rfl,True.intro⟩

end CWE.StorageMediumExamples
