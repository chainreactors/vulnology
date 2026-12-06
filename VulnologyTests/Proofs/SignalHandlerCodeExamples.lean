import VulnologyExamples.SignalHandlerCodeExamples

namespace VulnologyTests.Proofs.SignalHandlerCodeExamples

theorem signal_code_call_without_delivery : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerNonReentrantCall (model callProgram) .cleanup ∧ callProgram.associations = []
) :=
CWE.SignalHandlerCodeExamples.declared_call_needs_no_delivered_signal

theorem signal_code_call_is_async_unsafe : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerAsyncUnsafe (model callProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.handler_call_is_async_unsafe

theorem signal_code_later_body_call : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerNonReentrantCall (model secondCallProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.later_call_in_body_is_not_ignored

theorem signal_code_non_atomic_shared : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerAsyncUnsafe (model nonCallProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.non_atomic_shared_code_is_async_unsafe

theorem signal_code_non_reentrant_sequence : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerAsyncUnsafe (model nonReentrantProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.non_reentrant_sequence_need_not_be_a_call

theorem signal_code_non_call_is_not_479 : (
open CWE CWE.SignalHandlerCodeExamples in ¬ SignalHandlerNonReentrantCall (model nonCallProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.no_call_in_non_atomic_shared_code

theorem signal_code_safe_multiple_signals : (
open CWE CWE.SignalHandlerCodeExamples in MultipleSignalsSameHandler (model safeProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.safe_local_code_can_handle_two_signals

theorem signal_code_safely_interruptible : (
open CWE CWE.SignalHandlerCodeExamples in ¬ SignalHandlerAsyncUnsafe (model safeProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.pure_interruptible_handler_is_async_safe

theorem signal_code_safe_callee : (
open CWE CWE.SignalHandlerCodeExamples in ¬ SignalHandlerNonReentrantCall (model safeProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.safe_handler_has_no_non_reentrant_call

theorem signal_code_duplicate_same_signal : (
open CWE CWE.SignalHandlerCodeExamples in ¬ MultipleSignalsSameHandler (model repeatedSignalProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.repeated_same_signal_is_not_multiple_signals

theorem signal_code_same_body_different_handler : (
open CWE CWE.SignalHandlerCodeExamples in ¬ MultipleSignalsSameHandler (model distinctHandlersProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.identical_bodies_do_not_merge_handler_identity

theorem signal_code_ordinary_code : (
open CWE CWE.SignalHandlerCodeExamples in ¬ SignalHandlerNonReentrantCall (model ordinaryProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.ordinary_code_is_not_a_handler_body

theorem signal_code_wrong_handler_body : (
open CWE CWE.SignalHandlerCodeExamples in ¬ SignalHandlerNonReentrantCall (model unrelatedBodyProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.another_handlers_call_cannot_be_borrowed

theorem signal_code_undefined_handler : (
open CWE CWE.SignalHandlerCodeExamples in ¬ MultipleSignalsSameHandler (model missingHandlerProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.associations_do_not_define_a_missing_handler

theorem signal_code_exact_callee : (
open CWE CWE.SignalHandlerCodeExamples in ¬ (model safeProgram).nonReentrantFunction .pureLocal
) :=
CWE.SignalHandlerCodeExamples.exact_callee_is_required

theorem signal_code_same_program_associations : (
open CWE CWE.SignalHandlerCodeExamples in (model safeProgram).associated .cleanup .terminate ∧ ¬ (model callProgram).associated .cleanup .terminate
) :=
CWE.SignalHandlerCodeExamples.unrelated_program_associations_cannot_be_borrowed

theorem signal_code_repeat_intended_once : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerAsyncUnsafe (model onceOnlyProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.repeated_intended_once_code_needs_no_concurrent_call

theorem signal_code_repeat_prevented : (
open CWE CWE.SignalHandlerCodeExamples in ¬ SignalHandlerAsyncUnsafe (model onceOnlyProtectedProgram) .cleanup
) :=
CWE.SignalHandlerCodeExamples.preventing_repeat_preserves_intended_once_code

theorem case_828_inline_without_479 : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerAsyncUnsafe (model nonCallProgram) .cleanup ∧ ¬ SignalHandlerNonReentrantCall (model nonCallProgram) .cleanup
) :=
⟨CWE.SignalHandlerCodeExamples.non_atomic_shared_code_is_async_unsafe, CWE.SignalHandlerCodeExamples.no_call_in_non_atomic_shared_code⟩

end VulnologyTests.Proofs.SignalHandlerCodeExamples
