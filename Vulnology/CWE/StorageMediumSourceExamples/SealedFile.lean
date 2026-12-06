import Vulnology.CWE.StorageMediumStages.SealedFile

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sealedFileState : StorageMediumRuntime.State := StorageMediumStages.sealedFile_value.state.toOption.get (by rfl)
def sealedFileAdmission : Admitted sealedFile .file :=
  Admitted.ofIndices sealedFile .file sealedFileState (by rw [StorageMediumStages.sealedFile_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem sealedFile_is_not_313 (other : MediaRoles) (critical : Nat → Prop) :
    ¬ CleartextSensitiveFileOrDiskStorage (mediaModel sealedFileAdmission other critical) () :=
  sealed_carrier_excludes_all_cleartext_media sealedFileAdmission other critical 50 7 (by rfl) _

end CWE.StorageMediumExamples
