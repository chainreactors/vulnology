import Vulnology.CWE.FieldAliasObservation
import Vulnology.CWE.FieldAliasExposure

namespace CWE.FieldAlias.Examples

def returned : Observation := ⟨.publicAccess,.privateAccess,true,0,some 0,none,none⟩
def stored : Observation := ⟨.privateAccess,.privateAccess,true,0,none,some 2,some 2⟩

theorem returned_private : PrivateDataStructureReturnedFromPublicMethod returned.model := by decide
theorem returned_copy : ¬ PrivateDataStructureReturnedFromPublicMethod ({ returned with returned := some 3 } : Observation).model := by decide
theorem immutable_result : ¬ PrivateDataStructureReturnedFromPublicMethod ({ returned with arrayTyped := false } : Observation).model := by decide
theorem stored_public : PublicDataAssignedToPrivateArrayTypedField stored.model := by decide
theorem stored_copy : ¬ PublicDataAssignedToPrivateArrayTypedField ({ stored with assigned := some 3 } : Observation).model := by decide
theorem relinquished : ¬ PublicDataAssignedToPrivateArrayTypedField ({ stored with publicInput := none } : Observation).model := by decide
theorem return_without_store : ¬ PublicDataAssignedToPrivateArrayTypedField returned.model := by decide
theorem store_without_return : ¬ PrivateDataStructureReturnedFromPublicMethod stored.model := by decide

def returnPolicy : MutableHandoff.WritePolicy Unit Unit Unit Nat := ⟨fun _ _ _ => True,fun _ _ _ _ => some true⟩
def storePolicy : ControlSphereExposure Unit Unit Unit Nat Unit := ⟨fun _ _ _ _ _ => True,fun _ _ _ _ _ => some true⟩

theorem allowed_return : PrivateDataStructureReturnedFromPublicMethod returned.model ∧
    ¬ ExposureOfResourceToWrongSphere (returnPolicy.exposure (fun _ => returned.model.delivery)) () :=
  ⟨returned_private,approved_actual_provision_excludes_668 (fun _ _ _ _ _ => rfl)⟩

theorem allowed_store : PublicDataAssignedToPrivateArrayTypedField stored.model ∧
    ¬ ExposureOfResourceToWrongSphere (stored.model.assignmentExposure storePolicy) () :=
  ⟨stored_public,approved_actual_provision_excludes_668 (fun _ _ _ _ _ => rfl)⟩

end CWE.FieldAlias.Examples
