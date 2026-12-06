import VulnologyExamples.PointerResultExamples

namespace VulnologyTests.Proofs.PointerResultExamples

theorem pointer_result_all_checked_safe : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ∀ environment request, ¬ PointerReturnOutsideExpectedRange (model .checked environment request) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in checked_no_466

theorem pointer_result_all_actual_checked_expected : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ∀ environment request pointer, run .checked (some environment) request = .pointer pointer → Expected environment.expected pointer
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in fun _ _ _ => checked_expected

theorem pointer_result_all_valid_indices_return : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ∀ occurrence index, 0 ≤ index → index < 4 → run .checked (some environment) ⟨occurrence, some index⟩ = .pointer ⟨1, 4 + index⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in all_valid_indices_return

theorem pointer_result_actual_subbuffer_overrun : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in PointerReturnOutsideExpectedRange (model .uncheckedIndex environment request) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in outside_subbuffer

theorem pointer_result_actual_subbuffer_underflow : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in PointerReturnOutsideExpectedRange (model .uncheckedIndex environment ⟨12, some (-1)⟩) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in before_subbuffer

theorem pointer_result_actual_other_allocation : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in PointerReturnOutsideExpectedRange (model (.fixed ⟨2, 5⟩) environment ⟨13, none⟩) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in wrong_allocation

theorem pointer_result_actual_return_not_access : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .uncheckedIndex (some environment) request = .pointer ⟨1, 8⟩ ∧ run .checked (some environment) request = .error .outsideExpectedBuffer
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in unchecked_really_returns_memory_position

theorem pointer_result_approved_end_sentinel : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .checked (some endAllowed) request = .pointer ⟨1, 8⟩ ∧ ¬ PointerReturnOutsideExpectedRange (model .checked endAllowed request) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in approved_end_sentinel_available

theorem pointer_result_one_past_formation : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .checked (some { environment with expected := ⟨1, 16, 4, true⟩ }) request = .pointer ⟨1, 20⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in allocation_one_past_available

theorem pointer_result_empty_without_sentinel : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .checked (some { environment with expected := ⟨1, 4, 0, false⟩ }) ⟨14, some 0⟩ = .error .outsideExpectedBuffer
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in empty_without_sentinel_rejects

theorem pointer_result_empty_with_sentinel : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .checked (some { environment with expected := ⟨1, 4, 0, true⟩ }) ⟨14, some 0⟩ = .pointer ⟨1, 4⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in empty_with_sentinel_available

theorem pointer_result_all_null_no_pointer_witness : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ∀ environment request, ¬ PointerReturnOutsideExpectedRange (model .null environment request) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in null_not_466

theorem pointer_result_all_numbers_no_pointer_witness : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ∀ value environment request, ¬ PointerReturnOutsideExpectedRange (model (.constant value) environment request) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in number_not_466

theorem pointer_result_invalid_formation_error : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .uncheckedIndex (some environment) ⟨15, some (-5)⟩ = .error .outsideAllocation
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in invalid_formation_not_returned

theorem pointer_result_all_unknown_audited : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ∀ request history, execute (run .checked) none request history = (.error .unknownEnvironment, history ++ [⟨request.occurrence, .error .unknownEnvironment⟩])
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in unknown_environment_audited

theorem pointer_result_missing_index_audited : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in execute (run .checked) (some environment) ⟨16, none⟩ history = (.error .missingIndex, history ++ [⟨16, .error .missingIndex⟩])
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in missing_index_audited

theorem pointer_result_missing_expected_allocation_audited : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in execute (run .checked) (some ⟨fun _ => none, environment.expected⟩) request history = (.error .invalidExpectedAllocation, history ++ [⟨11, .error .invalidExpectedAllocation⟩])
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in missing_expected_allocation_audited

theorem pointer_result_invalid_expected_range_audited : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in execute (run .checked) (some { environment with expected := ⟨1, -1, 4, false⟩ }) request history = (.error .invalidExpectedRange, history ++ [⟨11, .error .invalidExpectedRange⟩])
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in invalid_expected_range_audited

theorem pointer_result_missing_return_allocation_audited : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in execute (run (.fixed ⟨3, 5⟩)) (some environment) request history = (.error .invalidReturnAllocation, history ++ [⟨11, .error .invalidReturnAllocation⟩])
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in missing_return_allocation_audited

theorem pointer_result_all_audit_retained : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ∀ operation environment request history, (execute operation environment request history).2 = history ++ [⟨request.occurrence, outcome (execute operation environment request history).1⟩]
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in execute_audit

theorem pointer_result_all_formed_legal_returns : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ∀ environment request index extent, checkEnvironment environment = .ok () → request.index = some index → environment.allocations environment.expected.allocation = some extent → 0 ≤ environment.expected.start + index → environment.expected.start + index ≤ extent → Expected environment.expected ⟨environment.expected.allocation, environment.expected.start + index⟩ → run .checked (some environment) request = .pointer ⟨environment.expected.allocation, environment.expected.start + index⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in checked_pointer_available

end VulnologyTests.Proofs.PointerResultExamples
