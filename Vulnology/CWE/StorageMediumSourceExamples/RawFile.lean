import Vulnology.CWE.StorageMediumStages.RawFile

namespace CWE.StorageMediumExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rawFileState : StorageMediumRuntime.State := StorageMediumStages.rawFile_value.state.toOption.get (by rfl)
def rawFileAdmission : Admitted rawFile .file :=
  Admitted.ofIndices rawFile .file rawFileState (by rw [StorageMediumStages.rawFile_evaluate]; rfl)
    ⟨0,by decide⟩ ⟨0,by decide⟩ (by rfl) (by rfl)

theorem rawFile_is_313 (other : MediaRoles) (critical : Nat → Prop) :
    CleartextSensitiveFileOrDiskStorage (mediaModel rawFileAdmission other critical) () := by
  refine ⟨rfl,rawFileAdmission.storage.resource,?_,Or.inl ⟨rfl,1,rfl⟩⟩
  exact (storedCleartext_iff rawFileAdmission (classified rawFile.context) critical _).mpr ⟨rfl,True.intro⟩

end CWE.StorageMediumExamples
