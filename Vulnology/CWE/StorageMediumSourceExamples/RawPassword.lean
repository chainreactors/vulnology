import Vulnology.CWE.StorageMediumStages.PasswordOnly

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rawPasswordState : StorageMediumRuntime.State := StorageMediumStages.rawPassword_value.state.toOption.get (by rfl)
def rawPasswordAdmission : Admitted rawPassword .password :=
  Admitted.ofIndices rawPassword .password rawPasswordState (by rw [StorageMediumStages.rawPassword_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem rawPassword_is_256 (sensitive critical : Nat → Prop) :
    PlaintextPasswordStorage (passwordModel rawPasswordAdmission sensitive critical) () := by
  apply (password_storage_iff rawPasswordAdmission sensitive critical).mpr
  exact ⟨⟨[⟨44,.file [10],7⟩],rfl,⟨44,.file [10],7⟩,List.mem_cons_self,rfl⟩,True.intro⟩

end CWE.StorageMediumExamples
