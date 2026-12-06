import VulnologyExamples.InsufficientAuthorityExamples

namespace VulnologyTests.Proofs.InsufficientAuthorityExamples

theorem authority_repaired_operation : (
open CWE CWE.InsufficientAuthorityExamples in ∀ request, ¬ ImproperInsufficientPrivilegeHandling (operation ExceptionExamples.repaired) request
) :=
CWE.InsufficientAuthorityExamples.repaired_responses

theorem authority_repaired_permission : (
open CWE CWE.InsufficientAuthorityExamples in ∀ request, ¬ ImproperInsufficientPermissionHandling (access ExceptionExamples.repaired) request
) :=
CWE.InsufficientAuthorityExamples.repaired_permissions

theorem authority_resource_binding : (
open CWE CWE.InsufficientAuthorityExamples in ¬ (access ExceptionExamples.repaired).permits deniedRequest deniedRequest.resource deniedRequest.action ((access ExceptionExamples.repaired).operation.held deniedRequest)
) :=
CWE.InsufficientAuthorityExamples.denied_by_actual_permissions

theorem authority_swallowed_denial : (
open CWE CWE.InsufficientAuthorityExamples in ImproperInsufficientPermissionHandling (access ExceptionExamples.swallowed) deniedRequest
) :=
CWE.InsufficientAuthorityExamples.swallowed_denial

theorem authority_uncaught_denial : (
open CWE CWE.InsufficientAuthorityExamples in ImproperInsufficientPermissionHandling (access ExceptionExamples.uncaught) deniedRequest
) :=
CWE.InsufficientAuthorityExamples.uncaught_denial

theorem authority_wrong_response : (
open CWE CWE.InsufficientAuthorityExamples in ImproperInsufficientPermissionHandling (access ExceptionExamples.wrongResponse) deniedRequest
) :=
CWE.InsufficientAuthorityExamples.wrong_response

theorem authority_denied_but_modified : (
open CWE CWE.InsufficientAuthorityExamples in (execute ExceptionExamples.wrongResponse deniedRequest).granted = false ∧ (execute ExceptionExamples.wrongResponse deniedRequest).modified = true
) :=
CWE.InsufficientAuthorityExamples.denied_but_modified

theorem authority_no_modification_denied : (
open CWE CWE.InsufficientAuthorityExamples in ∀ request, authorized request = false → (execute ExceptionExamples.repaired request).modified = false
) :=
CWE.InsufficientAuthorityExamples.repaired_does_not_modify_denied

theorem authority_owner_no_delegation : (
open CWE CWE.InsufficientAuthorityExamples in authorized { deniedRequest with actor := 7, canRead := false, canModify := false } = true
) :=
CWE.InsufficientAuthorityExamples.owner_needs_no_delegated_rights

theorem authority_public_read : (
open CWE CWE.InsufficientAuthorityExamples in authorized { deniedRequest with action := .read, canRead := false, resource := { deniedRequest.resource with publicRead := true } } = true
) :=
CWE.InsufficientAuthorityExamples.public_read_allowed

theorem authority_public_read_not_modify : (
open CWE CWE.InsufficientAuthorityExamples in authorized { deniedRequest with resource := { deniedRequest.resource with publicRead := true } } = false
) :=
CWE.InsufficientAuthorityExamples.public_read_does_not_allow_modify

theorem authority_delegated_modify : (
open CWE CWE.InsufficientAuthorityExamples in authorized { deniedRequest with canModify := true } = true
) :=
CWE.InsufficientAuthorityExamples.delegated_modify_allowed

theorem authority_sufficient : (
open CWE CWE.InsufficientAuthorityExamples in ∀ handler, ¬ ImproperInsufficientPermissionHandling (access handler) { deniedRequest with canModify := true }
) :=
CWE.InsufficientAuthorityExamples.sufficient_not_insufficient_handling

theorem authority_unreached : (
open CWE CWE.InsufficientAuthorityExamples in ∀ handler, ¬ ImproperInsufficientPermissionHandling (access handler) { deniedRequest with started := false }
) :=
CWE.InsufficientAuthorityExamples.unreached_not_handling_defect

theorem authority_unobserved_not_absent : (
open CWE CWE.InsufficientAuthorityExamples in ¬ ImproperInsufficientPrivilegeHandling { operation ExceptionExamples.swallowed with responded := fun _ _ => False } deniedRequest
) :=
CWE.InsufficientAuthorityExamples.unobserved_response_not_absence

theorem authority_permitted_noop : (
open CWE CWE.InsufficientAuthorityExamples in ¬ ImproperInsufficientPrivilegeHandling { operation ExceptionExamples.swallowed with intended := fun _ response => response = none } deniedRequest
) :=
CWE.InsufficientAuthorityExamples.permitted_noop_not_defect

theorem authority_outside_scope : (
open CWE CWE.InsufficientAuthorityExamples in ∀ request, ¬ ImproperInsufficientPrivilegeHandling { operation ExceptionExamples.swallowed with inScope := fun _ => False } request
) :=
CWE.InsufficientAuthorityExamples.outside_scope_not_defect

theorem authority_not_attempted : (
open CWE CWE.InsufficientAuthorityExamples in ¬ ImproperInsufficientPrivilegeHandling { operation ExceptionExamples.swallowed with attempted := fun _ => False } deniedRequest
) :=
CWE.InsufficientAuthorityExamples.operation_not_attempted

theorem authority_unusual_binding : (
open CWE CWE.InsufficientAuthorityExamples in ImproperExceptionalConditionHandling ((operation ExceptionExamples.swallowed).asExceptionalHandling (fun _ => True)) deniedRequest
) :=
CWE.InsufficientAuthorityExamples.denial_exceptional_with_binding

theorem authority_ordinary_not_exceptional : (
open CWE CWE.InsufficientAuthorityExamples in ¬ ImproperExceptionalConditionHandling ((operation ExceptionExamples.swallowed).asExceptionalHandling (fun _ => False)) deniedRequest
) :=
CWE.InsufficientAuthorityExamples.ordinary_denial_not_exceptional

theorem case_280_and_755_exceptional_denial : (
open CWE CWE.InsufficientAuthorityExamples in
ImproperInsufficientPermissionHandling (access ExceptionExamples.swallowed) deniedRequest ∧
  ImproperExceptionalConditionHandling ((access ExceptionExamples.swallowed).asPrivilegeHandling.asExceptionalHandling (fun _ => True)) deniedRequest
) :=
open CWE CWE.InsufficientAuthorityExamples in
⟨swallowed_denial, denial_exceptional_with_binding⟩

theorem case_280_ordinary_denial_outside_exception_contract : (
open CWE CWE.InsufficientAuthorityExamples in
ImproperInsufficientPermissionHandling (access ExceptionExamples.swallowed) deniedRequest ∧
  ¬ ImproperExceptionalConditionHandling ((access ExceptionExamples.swallowed).asPrivilegeHandling.asExceptionalHandling (fun _ => False)) deniedRequest
) :=
open CWE CWE.InsufficientAuthorityExamples in
⟨swallowed_denial, ordinary_denial_not_exceptional⟩

end VulnologyTests.Proofs.InsufficientAuthorityExamples
