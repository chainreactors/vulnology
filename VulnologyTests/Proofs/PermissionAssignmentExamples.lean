import VulnologyExamples.PermissionAssignmentExamples

namespace VulnologyTests.Proofs.PermissionAssignmentExamples

theorem permission_secure_grants : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ∀ request actor action, (assignment repaired).actual request actor request.target action → (assignment repaired).intended request actor request.target action
) :=
CWE.PermissionExamples.repaired_grants_intended

theorem permission_secure_732 : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ∀ request, ¬ IncorrectCriticalResourcePermissions (critical repaired) request
) :=
CWE.PermissionExamples.repaired_excludes_732

theorem permission_secure_276 : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ∀ request, ¬ IncorrectDefaultPermissions (installation repaired) request
) :=
CWE.PermissionExamples.repaired_excludes_276

theorem permission_secure_277 : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ∀ request, ¬ InsecureInheritedPermissions (inheritance repaired) request
) :=
CWE.PermissionExamples.repaired_excludes_277

theorem permission_secure_278 : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ∀ request, ¬ InsecurePreservedInheritedPermissions (inheritance repaired) request
) :=
CWE.PermissionExamples.repaired_excludes_278

theorem permission_user_policy : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ∀ request actor action, (assignment userAssigned).actual request actor request.target action ↔ request.desired.Allows actor action
) :=
CWE.PermissionExamples.userAssigned_matches_policy

theorem permission_user_assigned_279 : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ∀ request, ¬ IncorrectExecutionAssignedPermissions (runtime userAssigned) request
) :=
CWE.PermissionExamples.userAssigned_excludes_279

theorem permission_install_world_write : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in IncorrectDefaultPermissions (installation worldWritable) installationRequest
) :=
CWE.PermissionExamples.world_write_is_276

theorem permission_product_inheritance : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in InsecureInheritedPermissions (inheritance inherited) installationRequest
) :=
CWE.PermissionExamples.inherited_is_277

theorem permission_unaware_inheritance : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in InsecurePreservedInheritedPermissions (inheritance inherited) installationRequest
) :=
CWE.PermissionExamples.inherited_is_278

theorem permission_critical_inheritance : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in IncorrectCriticalResourcePermissions (critical inherited) installationRequest
) :=
CWE.PermissionExamples.inherited_is_732

theorem permission_runtime_user_mismatch : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in IncorrectExecutionAssignedPermissions (runtime worldWritable) runtimeRequest
) :=
CWE.PermissionExamples.runtime_world_write_is_279

theorem permission_runtime_not_installation : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ IncorrectDefaultPermissions (installation worldWritable) runtimeRequest
) :=
CWE.PermissionExamples.runtime_is_not_installation

theorem permission_aware_inheritance : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ InsecurePreservedInheritedPermissions (inheritance inherited) { installationRequest with aware := true }
) :=
CWE.PermissionExamples.awareness_excludes_278

theorem permission_involved_inheritance : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ InsecurePreservedInheritedPermissions (inheritance inherited) { installationRequest with involved := true }
) :=
CWE.PermissionExamples.involvement_excludes_278

theorem permission_external_source : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ InsecureInheritedPermissions (inheritance inherited) { installationRequest with productTemplate := false }
) :=
CWE.PermissionExamples.non_product_source_excludes_277

theorem permission_existing_target : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ InsecureInheritedPermissions (inheritance inherited) { installationRequest with operation := .copy }
) :=
CWE.PermissionExamples.existing_object_excludes_277

theorem permission_equality_not_origin : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ InsecureInheritedPermissions (inheritance worldWritable) installationRequest
) :=
CWE.PermissionExamples.assigned_equal_permissions_are_not_inherited

theorem permission_no_setting : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ∀ request, ¬ IncorrectCriticalResourcePermissions (critical (fun _ => none)) request
) :=
CWE.PermissionExamples.no_assignment_no_732

theorem permission_user_policy_insecure : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ IncorrectExecutionAssignedPermissions (runtime userAssigned) { runtimeRequest with desired := ⟨0, false, true⟩ } ∧ IncorrectCriticalResourcePermissions (critical userAssigned) { runtimeRequest with desired := ⟨0, false, true⟩ }
) :=
CWE.PermissionExamples.user_policy_can_be_insecure

theorem permission_security_user_differ : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in ¬ IncorrectCriticalResourcePermissions (critical repaired) { runtimeRequest with desired := ⟨0, false, true⟩ } ∧ IncorrectExecutionAssignedPermissions (runtime repaired) { runtimeRequest with desired := ⟨0, false, true⟩ }
) :=
CWE.PermissionExamples.security_policy_can_differ_from_user_policy

end VulnologyTests.Proofs.PermissionAssignmentExamples
