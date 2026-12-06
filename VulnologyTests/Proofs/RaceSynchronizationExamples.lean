import VulnologyExamples.RaceSynchronizationExamples

namespace VulnologyTests.Proofs.RaceSynchronizationExamples

theorem race_missing_has_modifying_window : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ConcurrentExecutionRace (raceWindow .missing task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.missing_has_modifying_window

theorem race_private_locks_have_modifying_window : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ConcurrentExecutionRace (raceWindow .differentLocks task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.private_locks_have_modifying_window

theorem race_early_release_has_modifying_window : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ConcurrentExecutionRace (raceWindow .earlyRelease task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.early_release_has_modifying_window

theorem race_lucky_observation_still_admits_race : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in (execute .missing task serial (initial cells)).cells.primary = 2 ∧
    (execute .missing task serial (initial cells)).conflicts.primary = false ∧
    ConcurrentExecutionRace (raceWindow .missing task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.lucky_observation_still_admits_race

theorem race_missing_has_invalid_thread_use : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ThreadExecutionRace (threadUse .missing task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.missing_has_invalid_thread_use

theorem race_private_locks_have_invalid_thread_use : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ThreadExecutionRace (threadUse .differentLocks task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.private_locks_have_invalid_thread_use

theorem race_lucky_observation_still_admits_thread_race : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in (execute .missing task serial (initial cells)).cells.primary = 2 ∧
    ThreadExecutionRace (threadUse .missing task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.lucky_observation_still_admits_threadRace

theorem race_blocked_is_not_an_access : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in (step .reference task .second (execute .reference task [.first] (initial cells))).1 = .blocked ∧
    (execute .reference task [.first, .second] (initial cells)).second.used = false
) :=
by exact CWE.RaceSynchronizationExamples.blocked_is_not_an_access

theorem race_reference_safe : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ¬ ConcurrentExecutionRace (raceWindow .reference task) (initial cells) ∧
    ¬ ThreadExecutionRace (threadUse .reference task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.reference_safe CWE.RaceSynchronizationExamples.task CWE.RaceSynchronizationExamples.cells

theorem race_atomic_safe : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ¬ ConcurrentExecutionRace (raceWindow .atomic task) (initial cells) ∧
    ¬ ThreadExecutionRace (threadUse .atomic task) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.atomic_safe CWE.RaceSynchronizationExamples.task CWE.RaceSynchronizationExamples.cells

theorem race_independent_resources_no_362 : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ¬ ConcurrentExecutionRace (raceWindow .missing independent) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.independent_resources_no_362 .missing

theorem race_no_exclusive_requirement_no_362 : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ¬ ConcurrentExecutionRace (raceWindow .missing ordinary) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.no_exclusive_requirement_no_362 .missing

theorem race_one_thread_no_366 : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ¬ ThreadExecutionRace (threadUse .missing { task with secondEnabled := false }) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.one_thread_no_366 .missing

theorem race_unrelated_resources_no_366 : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in ¬ ThreadExecutionRace (threadUse .missing independent) (initial cells)
) :=
by exact CWE.RaceSynchronizationExamples.unrelated_resources_no_366 .missing

theorem race_unsupported_actor_retains_effects_and_audit : (
open CWE CWE.SynchronizationRuntime CWE.RaceSynchronization CWE.RaceSynchronizationExamples in perform .missing (some ⟨70, task, cells⟩) [0, 0, 9, 1] ([] : List SynchronizationRuntime.Audit) =
      ⟨.error .unsupportedActor (some (execute .missing task [.first, .first] (initial cells))),
        ([] : List SynchronizationRuntime.Audit) ++ [⟨some 70, some 0, some .first, .advanced⟩,
          ⟨some 70, some 1, some .first, .advanced⟩,
          ⟨some 70, some 2, none, .error .unsupportedActor⟩]⟩
) :=
by exact CWE.RaceSynchronizationExamples.unsupported_actor_retains_effects_and_audit []

theorem case_366_and_362_shared_counter_under_exclusive_policy : (
open CWE CWE.RaceSynchronization CWE.SynchronizationRuntime CWE.RaceSynchronizationExamples in ThreadExecutionRace (threadUse .missing task) (initial cells) ∧ ConcurrentExecutionRace (raceWindow .missing task) (initial cells)
) :=
open CWE CWE.RaceSynchronization CWE.SynchronizationRuntime CWE.RaceSynchronizationExamples in ⟨missing_has_invalid_thread_use, missing_has_modifying_window⟩

theorem case_366_stale_thread_write_without_exclusive_policy : (
open CWE CWE.RaceSynchronization CWE.SynchronizationRuntime CWE.RaceSynchronizationExamples in ThreadExecutionRace (threadUse .missing ordinary) (initial cells) ∧ ¬ ConcurrentExecutionRace (raceWindow .missing ordinary) (initial cells)
) :=
open CWE CWE.RaceSynchronization CWE.SynchronizationRuntime CWE.RaceSynchronizationExamples in by
  refine ⟨?_, no_exclusive_requirement_no_362 .missing⟩
  apply execution_invalid_thread_use (schedule := [.first, .second, .first]) (first := .second) (second := .first) (resource := .primary)
  all_goals decide

end VulnologyTests.Proofs.RaceSynchronizationExamples
