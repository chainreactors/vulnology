import Vulnology.CWE.ThreadRaceWindow

namespace VulnologyTests.Proofs.ThreadRaceWindow

theorem case_366_to_362_stale_thread_write_changes_exclusively_held_resource : (
open CWE CWE.RaceSynchronization CWE.SynchronizationRuntime in ∀ {mode : Mode} {task : Task} {initialState : Machine}
    (weakness : ThreadExecutionRace (threadUse mode task) initialState)
    (required : ∀ resource, task.shared resource → task.required resource = true)
    (changed : ∀ before event after resource actor,
      (threadUse mode task).uses before event after resource actor →
      ¬ (threadUse mode task).validUse before event resource actor →
      Step mode task before event after → after.cells.read resource ≠ before.cells.read resource), ConcurrentExecutionRace (raceWindow mode task) initialState
) :=
@CWE.RaceSynchronization.invalidThreadWrite_with_exclusive_modification

end VulnologyTests.Proofs.ThreadRaceWindow
