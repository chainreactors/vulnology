import Vulnology.CWE.StorageMediumStages.RawGUI

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rawGUIState : StorageMediumRuntime.State := StorageMediumStages.rawGUI_value.state.toOption.get (by rfl)
def rawGUIAdmission : Admitted rawGUI .gui :=
  Admitted.ofIndices rawGUI .gui rawGUIState (by rw [StorageMediumStages.rawGUI_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨2,by decide⟩ (by rfl) (by rfl)

theorem rawGUI_is_317 (other : MediaRoles) (critical : Nat → Prop) :
    CleartextSensitiveGUIStorage (mediaModel rawGUIAdmission other critical) () := by
  refine ⟨rfl,rawGUIAdmission.storage.resource,?_,⟨rfl,rfl⟩⟩
  exact (storedCleartext_iff rawGUIAdmission (classified rawGUI.context) critical _).mpr ⟨rfl,True.intro⟩

end CWE.StorageMediumExamples
