import VulnologyExamples.PointerAssignmentExamples

namespace VulnologyTests.Proofs.PointerAssignmentExamples

theorem pointer_assignment_all_dynamic_safe : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ environment state request, ¬ FixedNonNullPointerAssignment (model .resolve environment state request) ()
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in resolve_no_587

theorem pointer_assignment_all_null_safe : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ environment state request, ¬ FixedNonNullPointerAssignment (model (.literal 0) environment state request) ()
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in literal_null_no_587

theorem pointer_assignment_all_nonnull_literal_defect : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ environment state request address, address ≠ 0 → FixedNonNullPointerAssignment (model (.literal address) environment state request) ()
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in actual_nonnull_literal

theorem pointer_assignment_all_resolved_available : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ environment state request address, environment.resolved = some address → apply .resolve (some environment) state request = assign state request address
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in resolved_assignment_available

theorem pointer_assignment_all_actual_writes : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ cells slot address, List.lookup slot (write cells slot address) = some address
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in write_lookup

theorem pointer_assignment_all_history_retained : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ program environment state request, (apply program environment state request).1.audit = state.audit
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in apply_preserves_history

theorem pointer_assignment_all_audit_retained : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ program environment state request, (execute program (apply program) environment state request).1.audit = state.audit ++ [⟨request.occurrence, request.slot, auditOutcome program (execute program (apply program) environment state request).2⟩]
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in execute_audit

theorem pointer_assignment_literal_actual_effect : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in (apply (.literal 4096) none state request).2 = .assigned 4096 ∧ List.lookup request.slot (apply (.literal 4096) none state request).1.cells = some 4096 ∧ List.lookup 7 (apply (.literal 4096) none state request).1.cells = some 19
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in literal_has_real_effect

theorem pointer_assignment_return_is_not_assignment : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ environment state request address, (apply (.constant address) environment state request).1.cells = state.cells ∧ (apply (.constant address) environment state request).2 = .returned address
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in returned_constant_does_not_assign

theorem pointer_assignment_all_returned_constants_no_defect : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ environment state request address, ¬ FixedNonNullPointerAssignment (model (.constant address) environment state request) ()
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in returned_constant_no_587

theorem pointer_assignment_dynamic_same_number_safe : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ¬ FixedNonNullPointerAssignment (model .resolve (some environment) state request) () ∧ (apply .resolve (some environment) state request).2 = .assigned 4096 ∧ List.lookup request.slot (apply .resolve (some environment) state request).1.cells = some 4096
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in dynamic_same_value_no_587

theorem pointer_assignment_unknown_env_error_audited : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ state request, execute .resolve (apply .resolve) none state request = ({ state with audit := state.audit ++ [⟨request.occurrence, request.slot, .error .unknownEnvironment⟩] }, .error .unknownEnvironment)
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in unknown_environment_audited

theorem pointer_assignment_unresolved_error_audited : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ∀ state request, execute .resolve (apply .resolve) (some ⟨none⟩) state request = ({ state with audit := state.audit ++ [⟨request.occurrence, request.slot, .error .unresolvedAddress⟩] }, .error .unresolvedAddress)
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in unresolved_address_audited

theorem pointer_assignment_zero_is_actually_written : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in List.lookup request.slot (apply (.literal 0) none state request).1.cells = some 0
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in write_lookup _ _ _

theorem pointer_assignment_no_null_fallback : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in (apply .resolve (some ⟨none⟩) state request).2 = .error .unresolvedAddress
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in by rfl

theorem pointer_assignment_no_built_in_fallback : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in (apply .resolve none state request).2 = .error .unknownEnvironment
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in by rfl

end VulnologyTests.Proofs.PointerAssignmentExamples
