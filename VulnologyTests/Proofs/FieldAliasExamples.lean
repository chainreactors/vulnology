import VulnologyExamples.FieldAliasExamples

namespace VulnologyTests.Proofs.FieldAliasExamples

theorem case_495_returned_private : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in PrivateDataStructureReturnedFromPublicMethod returned.model
) :=
CWE.FieldAlias.Examples.returned_private

theorem case_495_returned_copy : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in ¬ PrivateDataStructureReturnedFromPublicMethod ({ returned with returned := some 3 } : Observation).model
) :=
CWE.FieldAlias.Examples.returned_copy

theorem case_495_immutable_return : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in ¬ PrivateDataStructureReturnedFromPublicMethod ({ returned with arrayTyped := false } : Observation).model
) :=
CWE.FieldAlias.Examples.immutable_result

theorem case_495_store_only : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in ¬ PrivateDataStructureReturnedFromPublicMethod stored.model
) :=
CWE.FieldAlias.Examples.store_without_return

theorem case_495_without_668 : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in PrivateDataStructureReturnedFromPublicMethod returned.model ∧ ¬ ExposureOfResourceToWrongSphere (returnPolicy.exposure (fun _ => returned.model.delivery)) ()
) :=
CWE.FieldAlias.Examples.allowed_return

theorem case_496_stored_public : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in PublicDataAssignedToPrivateArrayTypedField stored.model
) :=
CWE.FieldAlias.Examples.stored_public

theorem case_496_stored_copy : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in ¬ PublicDataAssignedToPrivateArrayTypedField ({ stored with assigned := some 3 } : Observation).model
) :=
CWE.FieldAlias.Examples.stored_copy

theorem case_496_no_retained_reference : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in ¬ PublicDataAssignedToPrivateArrayTypedField ({ stored with publicInput := none } : Observation).model
) :=
CWE.FieldAlias.Examples.relinquished

theorem case_496_return_only : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in ¬ PublicDataAssignedToPrivateArrayTypedField returned.model
) :=
CWE.FieldAlias.Examples.return_without_store

theorem case_496_without_668 : (
open CWE CWE.FieldAlias CWE.FieldAlias.Examples in PublicDataAssignedToPrivateArrayTypedField stored.model ∧ ¬ ExposureOfResourceToWrongSphere (stored.model.assignmentExposure storePolicy) ()
) :=
CWE.FieldAlias.Examples.allowed_store

end VulnologyTests.Proofs.FieldAliasExamples
