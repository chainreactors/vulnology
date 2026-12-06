import Vulnology.CWE.FileAccessModel
import Vulnology.CWE.PackagedArtifacts

namespace CWE.PackagedArtifacts

structure Observation where
  kind : Option Kind
  productGenerated : Bool
  stored : Bool
  available : Bool
  authorization : Option Bool

def Observation.model (v : Observation) : Model Unit Unit Unit Unit where
  placement := ⟨fun _ _ _ => v.stored,fun _ _ _ => v.available,fun _ _ _ => v.authorization⟩
  repository := fun _ _ => v.kind = some .repository
  coreDump := fun _ _ => v.kind = some .coreDump
  productGenerated := fun _ _ => v.productGenerated
  accessListFile := fun _ _ => v.kind = some .accessList

theorem Observation.decision (v : Observation) (k : Kind) :
    exposed k v.model () ↔ v.kind = some k ∧ (k = .coreDump → v.productGenerated) ∧
      v.stored ∧ v.available ∧ v.authorization = some false := by
  cases k <;> simp [exposed,Model.qualifies,Observation.model,ContainerPlacement.ExposedAt,and_assoc]

instance (v : Observation) (k : Kind) : Decidable (exposed k v.model ()) := decidable_of_iff _ (v.decision k).symm

def denied (k : Kind) : Observation := ⟨some k,true,true,true,some false⟩

def allowedFile : FileAccess Unit Unit Unit := ⟨fun _ => True,fun _ _ _ => True,fun _ _ => some true⟩

theorem different_authority (k : Kind) :
    exposed k (denied k).model () ∧ ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors allowedFile () := by
  constructor
  · apply (Observation.decision ..).2
    simp [denied]
  · rintro ⟨_,_,_,_,deniedAccess⟩
    cases deniedAccess

theorem imported_dump : ¬ ExposureOfCoreDumpFile ({ denied .coreDump with productGenerated := false }).model () := by decide

end CWE.PackagedArtifacts
