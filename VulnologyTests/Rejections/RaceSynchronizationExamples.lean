import VulnologyTests.Assert
import VulnologyExamples.RaceSynchronizationExamples

namespace VulnologyTests.Rejections.RaceSynchronizationExamples

-- race-protected-borrows-missing-window
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ConcurrentExecutionRace (raceWindow .reference task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.missing_has_modifying_window

-- race-atomic-borrows-invalid-thread-use
expect_proof_error
example : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ThreadExecutionRace (threadUse .atomic task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.missing_has_invalid_thread_use

end VulnologyTests.Rejections.RaceSynchronizationExamples
