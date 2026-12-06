import VulnologyTests.Assert
import VulnologyExamples.DataPropagationExamples

namespace VulnologyTests.Rejections.DataPropagationExamples

-- 1475-partial-call-safe-overclaim
expect_proof_error
example : (
¬ CWE.IncompleteDataStatePropagation (CWE.DataPropagationInterpretation.model (CWE.DataPropagationExamples.known CWE.DataPropagationExamples.incompleteData) (CWE.DataPropagationExamples.actual CWE.DataPropagationExamples.incompleteData)) ()
) :=
CWE.DataPropagationExamples.partial_function_call_is_1475

-- 1475-partial-transition-safe-overclaim
expect_proof_error
example : (
¬ CWE.IncompleteDataStatePropagation (CWE.DataPropagationInterpretation.model { CWE.DataPropagationExamples.known CWE.DataPropagationExamples.incompleteData with key := CWE.DataPropagationExamples.stateKey } (CWE.DataPropagationExamples.transition CWE.DataPropagationExamples.incompleteData)) ()
) :=
CWE.DataPropagationExamples.partial_state_transition_is_1475

-- 1475-unknown-source-is-empty-overclaim
expect_proof_error
example : (
CWE.DataPropagationRuntime.evaluate .forward CWE.DataPropagationExamples.environment none CWE.DataPropagationExamples.machine CWE.DataPropagationExamples.request = CWE.DataPropagationRuntime.evaluate .forward CWE.DataPropagationExamples.environment (some []) CWE.DataPropagationExamples.machine CWE.DataPropagationExamples.request
) :=
by decide

-- 1475-abort-before-preserves-availability-overclaim
expect_proof_error
example : (
(CWE.DataPropagationRuntime.evaluate .abortBefore CWE.DataPropagationExamples.environment (some CWE.DataPropagationExamples.full) CWE.DataPropagationExamples.machine CWE.DataPropagationExamples.request).1.calls = (CWE.DataPropagationRuntime.evaluate .checked CWE.DataPropagationExamples.environment (some CWE.DataPropagationExamples.full) CWE.DataPropagationExamples.machine CWE.DataPropagationExamples.request).1.calls
) :=
by decide

-- 1475-receiver-failure-erases-effects-overclaim
expect_proof_error
example : (
(CWE.DataPropagationRuntime.evaluate .abortAfter CWE.DataPropagationExamples.environment (some CWE.DataPropagationExamples.incompleteData) CWE.DataPropagationExamples.machine CWE.DataPropagationExamples.request).1 = CWE.DataPropagationExamples.machine
) :=
by decide

end VulnologyTests.Rejections.DataPropagationExamples
