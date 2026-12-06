import VulnologyTests.Assert
import VulnologyExamples.SynchronizationExamples

namespace VulnologyTests.Rejections.SynchronizationExamples

-- synchronization-missing-safe-overclaim
expect_proof_error
example : (
¬ CWE.MissingSynchronization (CWE.SynchronizationInterpretation.protocol (CWE.SynchronizationRuntime.step .missing) CWE.SynchronizationExamples.sharedTask) (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
CWE.SynchronizationInterpretation.reference_no_820 CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.zeroCells

-- synchronization-lucky-trace-safe-overclaim
expect_proof_error
example : (
¬ CWE.IncorrectSynchronization (CWE.SynchronizationInterpretation.protocol (CWE.SynchronizationRuntime.step .differentLocks) CWE.SynchronizationExamples.sharedTask) (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
CWE.SynchronizationInterpretation.reference_no_821 CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.zeroCells

-- synchronization-missing-release-safe-overclaim
expect_proof_error
example : (
¬ CWE.ImproperLocking (CWE.SynchronizationInterpretation.locking (CWE.SynchronizationRuntime.step .missingRelease) CWE.SynchronizationExamples.sharedTask) (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
CWE.SynchronizationInterpretation.reference_no_667 CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.zeroCells

-- synchronization-blocked-is-acquired-overclaim
expect_proof_error
example : (
(CWE.SynchronizationInterpretation.history (CWE.SynchronizationRuntime.execute .reference CWE.SynchronizationExamples.sharedTask [.first, .second] (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells))).acquired .primary 1
) :=
by decide

-- synchronization-unknown-is-empty-overclaim
expect_proof_error
example : (
CWE.SynchronizationRuntime.interpretRequest none = .ok CWE.SynchronizationExamples.request
) :=
by rfl

-- synchronization-unsupported-is-success-overclaim
expect_proof_error
example : (
∃ state, (CWE.SynchronizationRuntime.perform .unsupported (some CWE.SynchronizationExamples.request) [0] []).outcome = .executed state
) :=
by exact ⟨CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells, rfl⟩

end VulnologyTests.Rejections.SynchronizationExamples
