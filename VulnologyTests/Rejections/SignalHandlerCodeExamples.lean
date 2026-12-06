import VulnologyTests.Assert
import VulnologyExamples.SignalHandlerCodeExamples

namespace VulnologyTests.Rejections.SignalHandlerCodeExamples

-- signal-code-ordinary-is-handler-overclaim
expect_proof_error
example : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerNonReentrantCall (model ordinaryProgram) .cleanup
) :=
by exact CWE.SignalHandlerCodeExamples.declared_call_needs_no_delivered_signal.1

-- signal-code-safe-interruption-is-unsafe-overclaim
expect_proof_error
example : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerAsyncUnsafe (model safeProgram) .cleanup
) :=
by exact CWE.SignalHandlerCodeExamples.handler_call_is_async_unsafe

-- signal-code-non-call-is-call-overclaim
expect_proof_error
example : (
open CWE CWE.SignalHandlerCodeExamples in SignalHandlerNonReentrantCall (model nonCallProgram) .cleanup
) :=
by exact CWE.SignalHandlerCodeExamples.later_call_in_body_is_not_ignored

-- signal-code-duplicate-signal-is-two-overclaim
expect_proof_error
example : (
open CWE CWE.SignalHandlerCodeExamples in MultipleSignalsSameHandler (model repeatedSignalProgram) .cleanup
) :=
by exact CWE.SignalHandlerCodeExamples.safe_local_code_can_handle_two_signals

-- signal-code-same-body-merges-identity-overclaim
expect_proof_error
example : (
open CWE CWE.SignalHandlerCodeExamples in MultipleSignalsSameHandler (model distinctHandlersProgram) .cleanup
) :=
by exact CWE.SignalHandlerCodeExamples.safe_local_code_can_handle_two_signals

-- signal-code-missing-definition-overclaim
expect_proof_error
example : (
open CWE CWE.SignalHandlerCodeExamples in MultipleSignalsSameHandler (model missingHandlerProgram) .cleanup
) :=
by exact CWE.SignalHandlerCodeExamples.safe_local_code_can_handle_two_signals

end VulnologyTests.Rejections.SignalHandlerCodeExamples
