import Vulnology.CWE.StorageMediumStages.SealedPassword

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sealedPasswordState : StorageMediumRuntime.State := StorageMediumStages.sealedPassword_value.state.toOption.get (by rfl)
def sealedPasswordAdmission : Admitted sealedPassword .password :=
  Admitted.ofIndices sealedPassword .password sealedPasswordState (by rw [StorageMediumStages.sealedPassword_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem sealed_password_is_not_256 (sensitive critical : Nat → Prop) :
    ¬ PlaintextPasswordStorage (passwordModel sealedPasswordAdmission sensitive critical) () := by
  intro vulnerable
  exact ((password_storage_iff sealedPasswordAdmission sensitive critical).mp vulnerable).2

end CWE.StorageMediumExamples
