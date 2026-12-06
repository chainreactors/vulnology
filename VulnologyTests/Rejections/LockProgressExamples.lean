import VulnologyTests.Assert
import VulnologyExamples.LockProgressExamples

namespace VulnologyTests.Rejections.LockProgressExamples

-- lock-progress-blocked-is-acquired-overclaim
expect_proof_error
example : (
(CWE.LockProgressExamples.doubleLockState.trace.getLast?.bind (fun record => record.execution.acquired)) = some .primary
) :=
by rfl

-- lock-progress-pool-overpost-is-real-release-overclaim
expect_proof_error
example : (
(CWE.LockProgressExamples.poolUnlockState.trace.getLast?.bind (fun record => record.execution.released)) = some .primary
) :=
by rfl

-- lock-progress-unknown-is-safe-overclaim
expect_proof_error
example : (
CWE.LockProgressRuntime.interpretRequest none = .ok CWE.LockProgressExamples.request
) :=
by rfl

end VulnologyTests.Rejections.LockProgressExamples
