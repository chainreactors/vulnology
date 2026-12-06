import VulnologyTests.Assert
import VulnologyExamples.SensitiveSignalExamples

namespace VulnologyTests.Rejections.SensitiveSignalExamples

-- sensitive-signal-static-479-is-432-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in DangerousSignalHandlerNotDisabled (execution noSignals) (interpretation noSignals) (initial noSignals)
) :=
by exact CWE.SensitiveSignalExamples.static_nonreentrant_code_does_not_establish_432.1

-- sensitive-signal-static-828-is-432-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in DangerousSignalHandlerNotDisabled (execution noSignals) (interpretation noSignals) (initial noSignals)
) :=
by exact CWE.SensitiveSignalExamples.static_async_unsafe_code_does_not_establish_432.1

-- sensitive-signal-safe-831-is-432-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in DangerousSignalHandlerNotDisabled (execution pureProduct) (interpretation pureProduct) (initial pureProduct)
) :=
by exact CWE.SensitiveSignalExamples.local_multiple_signal_handler_is_safe_for_all_schedules.1

-- sensitive-signal-protected-program-borrows-unprotected-proof
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in DangerousSignalHandlerNotDisabled (execution protectedProgram) (interpretation protectedProgram) (initial protectedProgram)
) :=
by exact CWE.SensitiveSignalExamples.unprevented_handler_entry_window

-- sensitive-signal-regular-work-is-original-handler-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in running regularSensitive .first 0
) :=
by decide

-- sensitive-signal-old-entry-is-still-running-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in running returned .first 1
) :=
by decide

-- sensitive-signal-wrong-scope-borrows-sensitive-window
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in entryWhileSensitive product firstBusy (.deliver 1) incomingEntered .first 1 .second 2 (.data .primary) 89
) :=
by decide

-- sensitive-signal-masked-request-is-entry-overclaim
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (step protectedProgram safeMiddle (.deliver 1)).entries.length = 2
) :=
by rfl

-- sensitive-signal-dead-suffix-borrows-body-capability
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in HandlerCanExecute deadSuffix .first (.beginShared .primary)
) :=
by exact CWE.SensitiveSignalExamples.first_body_really_uses_shared_data

-- sensitive-signal-late-error-erases-partial-effect
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in (perform product [.deliver 0, .run 1, .deliver 1, .unsupported 9] (initial product)).state.primary = 0
) :=
by rfl

-- sensitive-signal-coarse-after-exit-borrows-before-window
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in entryWhileSensitive product firstBusy (.deliver 1) { incomingEntered with working := [] } .first 1 .second 2 (.data .primary) 90
) :=
by decide

-- sensitive-signal-incoming-entry-is-already-body-observation
expect_proof_error
example : (
open CWE CWE.SignalRaceRuntime CWE.SensitiveSignalRuntime CWE.SensitiveSignalExamples in incomingEntered.observations = [⟨2, .primary, 1⟩]
) :=
by rfl

end VulnologyTests.Rejections.SensitiveSignalExamples
