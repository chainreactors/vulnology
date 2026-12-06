import VulnologyTests.Assert
import VulnologyExamples.BlockingContextExamples

namespace VulnologyTests.Rejections.BlockingContextExamples

-- blocking-context-reject-actor-count-is-not-thread-model
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in multiDesign.threading = .singleLoopThread
) :=
by rfl

-- blocking-context-reject-quiet-observation-is-not-capability-refutation
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in ¬ BlockingCodeInNonblockingContext (interpretation step .reference task) inlineDesign (initial request.cells)
) :=
by intro h; exact h

-- blocking-context-reject-worker-code-is-not-unblocked
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in (step .reference task .first externalHolds).1 = .advanced
) :=
by rfl

-- blocking-context-reject-unknown-thread-is-not-approved
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in interpretDesign inlineDesign (some ⟨some .nonblocking,none,some .first,some .inlineLoop⟩) = .ok inlineDesign
) :=
by rfl

-- blocking-context-reject-empty-schedule-is-not-completion
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in (initial request.cells).first.phase = .ended
) :=
by rfl

-- blocking-context-reject-old-block-is-not-new-call
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in (step .reference task .first oldBlocked).1 = .blocked
) :=
by rfl

-- blocking-context-reject-unknown-design-is-not-approved
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in interpretDesign inlineDesign none = .ok inlineDesign
) :=
by rfl

-- blocking-context-reject-atomic-cannot-borrow-blocking-witness
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.BlockingContext CWE.BlockingContextExamples in BlockingCodeInNonblockingContext (interpretation step .atomic task) inlineDesign (initial request.cells)
) :=
CWE.BlockingContextExamples.reference_has_feasible_blocking_capability

end VulnologyTests.Rejections.BlockingContextExamples
