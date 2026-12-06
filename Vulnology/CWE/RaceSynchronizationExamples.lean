import Vulnology.CWE.RaceSynchronizationInterpretation

namespace CWE.RaceSynchronizationExamples

open SynchronizationRuntime RaceSynchronization

abbrev task : Task := ⟨.primary, .primary, true, true, true, true⟩
abbrev independent : Task := { task with secondResource := .secondary }
abbrev ordinary : Task := { task with primaryExclusive := false, secondaryExclusive := false }
abbrev cells : Cells := ⟨0, 0⟩
abbrev serial : List Actor := [.first, .first, .first, .second, .second, .second]

theorem missing_has_modifying_window :
    ConcurrentExecutionRace (raceWindow .missing task) (initial cells) := by
  apply execution_modification_window (schedule := [.first, .second])
    (actor := .first) (resource := .primary) (owner := .second)
  all_goals decide

theorem private_locks_have_modifying_window :
    ConcurrentExecutionRace (raceWindow .differentLocks task) (initial cells) := by
  apply execution_modification_window (schedule := [.first, .second])
    (actor := .first) (resource := .primary) (owner := .second)
  all_goals decide

theorem early_release_has_modifying_window :
    ConcurrentExecutionRace (raceWindow .earlyRelease task) (initial cells) := by
  apply execution_modification_window (schedule := [.first, .first, .second])
    (actor := .first) (resource := .primary) (owner := .second)
  all_goals decide

theorem lucky_observation_still_admits_race :
    (execute .missing task serial (initial cells)).cells.primary = 2 ∧
    (execute .missing task serial (initial cells)).conflicts.primary = false ∧
    ConcurrentExecutionRace (raceWindow .missing task) (initial cells) :=
  ⟨rfl, rfl, missing_has_modifying_window⟩

theorem missing_has_invalid_thread_use :
    ThreadExecutionRace (threadUse .missing task) (initial cells) := by
  apply execution_invalid_thread_use (schedule := [.first, .second, .first])
    (first := .second) (second := .first) (resource := .primary)
  all_goals decide

theorem private_locks_have_invalid_thread_use :
    ThreadExecutionRace (threadUse .differentLocks task) (initial cells) := by
  apply execution_invalid_thread_use (schedule := [.first, .second, .first])
    (first := .second) (second := .first) (resource := .primary)
  all_goals decide

theorem lucky_observation_still_admits_threadRace :
    (execute .missing task serial (initial cells)).cells.primary = 2 ∧
    ThreadExecutionRace (threadUse .missing task) (initial cells) :=
  ⟨rfl, missing_has_invalid_thread_use⟩

theorem reference_safe (task cells) :
    ¬ ConcurrentExecutionRace (raceWindow .reference task) (initial cells) ∧
    ¬ ThreadExecutionRace (threadUse .reference task) (initial cells) := reference_excludes_both task cells

theorem atomic_safe (task cells) :
    ¬ ConcurrentExecutionRace (raceWindow .atomic task) (initial cells) ∧
    ¬ ThreadExecutionRace (threadUse .atomic task) (initial cells) := atomic_excludes_both task cells

theorem independent_resources_no_362 (mode) :
    ¬ ConcurrentExecutionRace (raceWindow mode independent) (initial cells) :=
  no_shared_resource_excludes_race (by intro resource; cases resource <;> decide)

theorem no_exclusive_requirement_no_362 (mode) :
    ¬ ConcurrentExecutionRace (raceWindow mode ordinary) (initial cells) :=
  no_exclusive_requirement_excludes_race (by intro resource; cases resource <;> rfl)

theorem one_thread_no_366 (mode) :
    ¬ ThreadExecutionRace (threadUse mode { task with secondEnabled := false }) (initial cells) := by
  rintro ⟨_, _, _, _, _, first, second, _, _, _, _, _, different, simultaneous, _⟩
  cases first <;> cases second <;> simp_all [Task.enabled]

theorem unrelated_resources_no_366 (mode) :
    ¬ ThreadExecutionRace (threadUse mode independent) (initial cells) := by
  rintro ⟨_, _, _, _, resource, first, second, _, _, _, _, _, different, simultaneous, _⟩
  have one := simultaneous.2.2.1
  have two := simultaneous.2.2.2.1
  cases first <;> cases second <;> cases resource <;> simp_all [Task.target, independent, task]

theorem blocked_is_not_an_access :
    (step .reference task .second (execute .reference task [.first] (initial cells))).1 = .blocked ∧
    (execute .reference task [.first, .second] (initial cells)).second.used = false := ⟨rfl, rfl⟩

theorem unsupported_actor_retains_effects_and_audit (history : List Audit) :
    perform .missing (some ⟨70, task, cells⟩) [0, 0, 9, 1] history =
      ⟨.error .unsupportedActor (some (execute .missing task [.first, .first] (initial cells))),
        history ++ [⟨some 70, some 0, some .first, .advanced⟩,
          ⟨some 70, some 1, some .first, .advanced⟩,
          ⟨some 70, some 2, none, .error .unsupportedActor⟩]⟩ := by
  change (⟨.error .unsupportedActor (some (execute .missing task [.first, .first] (initial cells))),
    ((history ++ [⟨some 70, some 0, some .first, .advanced⟩]) ++
      [⟨some 70, some 1, some .first, .advanced⟩]) ++
      [⟨some 70, some 2, none, .error .unsupportedActor⟩]⟩ : Output) = _
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end CWE.RaceSynchronizationExamples
