import Vulnology.CWE.StorageMediumStages.RawMemory

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rawMemoryState : StorageMediumRuntime.State := StorageMediumStages.rawMemory_value.state.toOption.get (by rfl)
def rawMemoryAdmission : Admitted rawMemory .memory :=
  Admitted.ofIndices rawMemory .memory rawMemoryState (by rw [StorageMediumStages.rawMemory_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem rawMemory_is_316 (other : MediaRoles) (critical : Nat → Prop) :
    CleartextSensitiveMemoryStorage (mediaModel rawMemoryAdmission other critical) () := by
  refine ⟨rfl,rawMemoryAdmission.storage.resource,?_,⟨rfl,0,1,rfl⟩⟩
  exact (storedCleartext_iff rawMemoryAdmission (classified rawMemory.context) critical _).mpr ⟨rfl,True.intro⟩

end CWE.StorageMediumExamples
