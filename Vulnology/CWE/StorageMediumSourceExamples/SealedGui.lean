import Vulnology.CWE.StorageMediumStages.SealedGUI

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sealedGUIState : StorageMediumRuntime.State := StorageMediumStages.sealedGUI_value.state.toOption.get (by rfl)
def sealedGUIAdmission : Admitted sealedGUI .gui :=
  Admitted.ofIndices sealedGUI .gui sealedGUIState (by rw [StorageMediumStages.sealedGUI_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨2,by decide⟩ (by rfl) (by rfl)

theorem sealedGUI_is_not_317 (other : MediaRoles) (critical : Nat → Prop) :
    ¬ CleartextSensitiveGUIStorage (mediaModel sealedGUIAdmission other critical) () :=
  sealed_carrier_excludes_all_cleartext_media sealedGUIAdmission other critical 50 7 (by rfl) _

end CWE.StorageMediumExamples
