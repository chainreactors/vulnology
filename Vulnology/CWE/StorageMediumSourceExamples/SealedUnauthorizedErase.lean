import Vulnology.CWE.StorageMediumStages.EraseAccess

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def unauthorizedEraseState : StorageMediumRuntime.State := StorageMediumStages.unauthorizedErase_value.state.toOption.get (by rfl)
def unauthorizedEraseAdmission : Admitted unauthorizedErase .access :=
  Admitted.ofIndices unauthorizedErase .access unauthorizedEraseState (by rw [StorageMediumStages.unauthorizedErase_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem sealed_unauthorized_erase_is_922 (critical : Nat → Prop) :
    InsecureSensitiveStorage (accessModel unauthorizedEraseAdmission critical) () := by
  apply unauthorized_erase_establishes_insecure_storage unauthorizedEraseAdmission critical 3 rfl rfl rfl
  exact ⟨{unauthorizedEraseAdmission.storage.snapshot with store := [⟨0,none,0,.directory⟩],filePaths := []},rfl⟩

end CWE.StorageMediumExamples
