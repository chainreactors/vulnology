import VulnologyExamples.PrivilegeBoundaryExamples

namespace VulnologyTests.Proofs.PrivilegeBoundaryExamples

theorem privilege_boundary_no_residual : (
open CWE CWE.PrivilegeBoundaryExamples in ∀ request right, ¬ (boundary repaired).Residual request right
) :=
CWE.PrivilegeBoundaryExamples.repaired_removes_residual

theorem privilege_boundary_repaired_handoff : (
open CWE CWE.PrivilegeBoundaryExamples in ∀ request, ¬ PrivilegeDropBeforeHandoffFailure (handoff repaired) request
) :=
CWE.PrivilegeBoundaryExamples.repaired_excludes_handoff

theorem privilege_boundary_repaired_exit : (
open CWE CWE.PrivilegeBoundaryExamples in ∀ request, ¬ LeastPrivilegeViolation (operationExit repaired) request
) :=
CWE.PrivilegeBoundaryExamples.repaired_excludes_exit

theorem privilege_boundary_preserves_invoking : (
open CWE CWE.PrivilegeBoundaryExamples in ∀ request right, right ∈ restored request ↔ right ∈ request.before ∧ right ∈ request.caller
) :=
CWE.PrivilegeBoundaryExamples.restored_exact_membership

theorem privilege_boundary_omitted_handoff : (
open CWE CWE.PrivilegeBoundaryExamples in PrivilegeDropBeforeHandoffFailure (handoff omitted) elevated
) :=
CWE.PrivilegeBoundaryExamples.omitted_handoff

theorem privilege_boundary_omitted_exit : (
open CWE CWE.PrivilegeBoundaryExamples in LeastPrivilegeViolation (operationExit omitted) elevated
) :=
CWE.PrivilegeBoundaryExamples.omitted_exit

theorem privilege_boundary_supplementary_handoff : (
open CWE CWE.PrivilegeBoundaryExamples in PrivilegeDropBeforeHandoffFailure (handoff rootOnly) elevated
) :=
CWE.PrivilegeBoundaryExamples.supplementary_privilege_at_handoff

theorem privilege_boundary_supplementary_exit : (
open CWE CWE.PrivilegeBoundaryExamples in LeastPrivilegeViolation (operationExit rootOnly) elevated
) :=
CWE.PrivilegeBoundaryExamples.supplementary_privilege_at_exit

theorem privilege_boundary_late_final_correct : (
open CWE CWE.PrivilegeBoundaryExamples in ∀ request, (lateRestore request).final = (repaired request).final
) :=
CWE.PrivilegeBoundaryExamples.late_final_state_is_repaired

theorem privilege_boundary_late_handoff : (
open CWE CWE.PrivilegeBoundaryExamples in PrivilegeDropBeforeHandoffFailure (handoff lateRestore) elevated
) :=
CWE.PrivilegeBoundaryExamples.late_handoff_still_defective

theorem privilege_boundary_late_exit : (
open CWE CWE.PrivilegeBoundaryExamples in LeastPrivilegeViolation (operationExit lateRestore) elevated
) :=
CWE.PrivilegeBoundaryExamples.late_exit_still_defective

theorem privilege_boundary_no_handoff : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ PrivilegeDropBeforeHandoffFailure (handoff omitted) { elevated with transferred := false }
) :=
CWE.PrivilegeBoundaryExamples.no_handoff_no_271

theorem privilege_boundary_exit_without_handoff : (
open CWE CWE.PrivilegeBoundaryExamples in LeastPrivilegeViolation (operationExit omitted) { elevated with transferred := false }
) :=
CWE.PrivilegeBoundaryExamples.no_handoff_can_have_272

theorem privilege_boundary_no_completion : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ LeastPrivilegeViolation (operationExit omitted) { elevated with completed := false }
) :=
CWE.PrivilegeBoundaryExamples.no_completion_no_272

theorem privilege_boundary_handoff_without_operation : (
open CWE CWE.PrivilegeBoundaryExamples in PrivilegeDropBeforeHandoffFailure (handoff omitted) { elevated with completed := false }
) :=
CWE.PrivilegeBoundaryExamples.no_completion_can_have_271

theorem privilege_boundary_not_carried : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ PrivilegeDropBeforeHandoffFailure { handoff omitted with carried := fun _ _ _ => False } elevated
) :=
CWE.PrivilegeBoundaryExamples.not_carried_no_271

theorem privilege_boundary_unrelated_right : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ LeastPrivilegeViolation (operationExit omitted) { elevated with needed := [] }
) :=
CWE.PrivilegeBoundaryExamples.unrelated_privilege_no_272

theorem privilege_boundary_permitted_delegation : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ PrivilegeDropBeforeHandoffFailure { handoff omitted with boundary := { boundary omitted with mustDrop := fun _ _ => False } } elevated
) :=
CWE.PrivilegeBoundaryExamples.permitted_delegation_no_271

theorem privilege_boundary_no_new_elevation : (
open CWE CWE.PrivilegeBoundaryExamples in ¬ LeastPrivilegeViolation (operationExit omitted) { elevated with caller := elevated.before }
) :=
CWE.PrivilegeBoundaryExamples.no_new_elevation_no_272

theorem privilege_boundary_invoking_right_retained : (
open CWE CWE.PrivilegeBoundaryExamples in 42 ∈ (repaired elevated).atBoundary
) :=
CWE.PrivilegeBoundaryExamples.invoking_right_retained

end VulnologyTests.Proofs.PrivilegeBoundaryExamples
