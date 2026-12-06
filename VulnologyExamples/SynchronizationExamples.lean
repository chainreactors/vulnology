import Vulnology.CWE.SynchronizationInterpretation

namespace CWE.SynchronizationExamples

open SynchronizationRuntime SynchronizationInterpretation

abbrev sharedTask : Task := ⟨.primary, .primary, true, true, true, true⟩
abbrev disjointTask : Task := { sharedTask with secondResource := .secondary }
abbrev oneParticipant : Task := { sharedTask with secondEnabled := false }
abbrev ordinaryTask : Task := { sharedTask with primaryExclusive := false, secondaryExclusive := false }
abbrev zeroCells : Cells := ⟨0, 0⟩
abbrev serial : List Actor := [.first, .first, .first, .second, .second, .second]
abbrev interleaved : List Actor := [.first, .second, .first, .second, .first, .second]
abbrev early : List Actor := [.first, .first, .second, .second, .first, .second, .first, .second]
abbrev rawSerial : List Nat := [0, 0, 0, 1, 1, 1]
abbrev rawInterleaved : List Nat := [0, 1, 0, 1, 0, 1]
abbrev rawEarly : List Nat := [0, 0, 1, 1, 0, 1, 0, 1]
abbrev request : Request := ⟨50, sharedTask, zeroCells⟩
abbrev wrongOwnerRequest : Request := { request with task := disjointTask }

theorem reference_all_no_662 (task cells) :
    ¬ ImproperSynchronization (protocol (step .reference) task) (initial cells) := reference_no_662 task cells
theorem reference_all_no_667 (task cells) :
    ¬ ImproperLocking (locking (step .reference) task) (initial cells) := reference_no_667 task cells
theorem reference_all_no_820 (task cells) :
    ¬ MissingSynchronization (protocol (step .reference) task) (initial cells) := reference_no_820 task cells
theorem reference_all_no_821 (task cells) :
    ¬ IncorrectSynchronization (protocol (step .reference) task) (initial cells) := reference_no_821 task cells
theorem reference_all_legal_steps_available (task actor state)
    (good : ReferenceInvariant task state) (runnable : Runnable task actor state) :
    (step .reference task actor state).1 = .advanced := reference_available task actor state good runnable

theorem reference_real_updates (cells : Cells) :
    (execute .reference sharedTask serial (initial cells)).cells.primary = cells.primary + 2 ∧
    (execute .reference sharedTask serial (initial cells)).first.phase = .ended ∧
    (execute .reference sharedTask serial (initial cells)).second.phase = .ended ∧
    (execute .reference sharedTask serial (initial cells)).first.held = none ∧
    (execute .reference sharedTask serial (initial cells)).second.held = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem missing_actual_overlap :
    ImproperSynchronization (protocol (step .missing) sharedTask) (initial zeroCells) :=
  execution_conflict (schedule := interleaved) (resource := .primary) (by decide) rfl rfl

theorem missing_without_harm_premise :
    MissingSynchronization (protocol (step .missing) sharedTask) (initial zeroCells) :=
  ⟨[.first], _, execute_runs _ _ _ _, .primary, .first, trivial, by decide, rfl,
    ⟨rfl, rfl, rfl⟩, by decide⟩

theorem wrong_lock_actual_overlap :
    ImproperSynchronization (protocol (step .differentLocks) sharedTask) (initial zeroCells) :=
  execution_conflict (schedule := interleaved) (resource := .primary) (by decide) rfl rfl

theorem early_unlock_actual_overlap :
    ImproperSynchronization (protocol (step .earlyRelease) sharedTask) (initial zeroCells) :=
  execution_conflict (schedule := early) (resource := .primary) (by decide) rfl rfl

theorem actual_lost_updates :
    (execute .missing sharedTask interleaved (initial zeroCells)).cells.primary = 1 ∧
    (execute .differentLocks sharedTask interleaved (initial zeroCells)).cells.primary = 1 ∧
    (execute .earlyRelease sharedTask early (initial zeroCells)).cells.primary = 1 := ⟨rfl, rfl, rfl⟩

theorem lucky_serial_trace_is_not_correct_synchronization :
    (execute .differentLocks sharedTask serial (initial zeroCells)).cells.primary = 2 ∧
    (execute .differentLocks sharedTask serial (initial zeroCells)).conflicts.primary = false ∧
    IncorrectSynchronization (protocol (step .differentLocks) sharedTask) (initial zeroCells) := by
  refine ⟨rfl, rfl, serial, _, execute_runs _ _ _ _, .primary, .first,
    trivial, by decide, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  intro correct
  have clean := (correct interleaved _ (execute_runs _ _ _ _)).1
  change true = false at clean
  cases clean

theorem early_release_incorrect_synchronization :
    IncorrectSynchronization (protocol (step .earlyRelease) sharedTask) (initial zeroCells) := by
  refine ⟨early, _, execute_runs _ _ _ _, .primary, .first, trivial, by decide, rfl,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  intro correct
  have clean := (correct early _ (execute_runs _ _ _ _)).1
  change true = false at clean
  cases clean

theorem wrong_lock_violates_lock_contract :
    ImproperLocking (locking (step .differentLocks) sharedTask) (initial zeroCells) := by
  apply execution_lock_failure (schedule := [.first]) (lock := .firstPrivate) (actor := .first)
  · change ∃ record ∈ (execute .differentLocks sharedTask [.first] (initial zeroCells)).trace,
      record.actor = .first ∧ _
    decide
  · change lockUnexpected (execute .differentLocks sharedTask [.first] (initial zeroCells)).first
    decide

theorem early_release_violates_lock_contract :
    ImproperLocking (locking (step .earlyRelease) sharedTask) (initial zeroCells) := by
  apply execution_lock_failure (schedule := [.first, .first]) (lock := .primary) (actor := .first)
  · change ∃ record ∈ (execute .earlyRelease sharedTask [.first, .first] (initial zeroCells)).trace,
      record.actor = .first ∧ _
    decide
  · change lockUnexpected (execute .earlyRelease sharedTask [.first, .first] (initial zeroCells)).first
    decide

theorem ended_without_release_violates_lock_contract :
    ImproperLocking (locking (step .missingRelease) sharedTask) (initial zeroCells) := by
  apply execution_lock_failure (schedule := [.first, .first, .first]) (lock := .primary) (actor := .first)
  · change ∃ record ∈ (execute .missingRelease sharedTask [.first, .first, .first] (initial zeroCells)).trace,
      record.actor = .first ∧ _
    decide
  · change lockUnexpected (execute .missingRelease sharedTask [.first, .first, .first] (initial zeroCells)).first
    decide

theorem missing_release_really_blocks_other_participant :
    (execute .missingRelease sharedTask [.first, .first, .first] (initial zeroCells)).first.phase = .ended ∧
    (execute .missingRelease sharedTask [.first, .first, .first] (initial zeroCells)).first.held = some .primary ∧
    (step .missingRelease sharedTask .second
      (execute .missingRelease sharedTask [.first, .first, .first] (initial zeroCells))).1 = .blocked ∧
    (execute .missingRelease sharedTask [.first, .first, .first, .second] (initial zeroCells)).cells.primary = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem missing_release_incorrect_coordination :
    IncorrectSynchronization (protocol (step .missingRelease) sharedTask) (initial zeroCells) := by
  let schedule : List Actor := [.first, .first, .first]
  refine ⟨schedule, _, execute_runs _ _ _ _, .primary, .first, trivial, by decide, rfl,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  intro correct
  have good := (correct schedule _ (execute_runs _ _ _ _)).2 .first rfl
  apply good
  change lockUnexpected (execute .missingRelease sharedTask schedule (initial zeroCells)).first
  decide

theorem wrong_owner_call_is_real_and_not_a_release :
    (execute .wrongOwner disjointTask [.first, .second, .first] (initial zeroCells)).first.lockFailure = true ∧
    (execute .wrongOwner disjointTask [.first, .second, .first] (initial zeroCells)).first.held = some .primary ∧
    (execute .wrongOwner disjointTask [.first, .second, .first] (initial zeroCells)).second.held = some .secondary ∧
    ¬ (history (execute .wrongOwner disjointTask [.first, .second, .first] (initial zeroCells))).released .secondary 2 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

theorem wrong_owner_lock_contract :
    ImproperLocking (locking (step .wrongOwner) disjointTask) (initial zeroCells) := by
  apply execution_lock_failure (schedule := [.first, .second, .first]) (lock := .secondary) (actor := .first)
  · change ∃ record ∈ (execute .wrongOwner disjointTask [.first, .second, .first] (initial zeroCells)).trace,
      record.actor = .first ∧ _
    decide
  · change lockUnexpected (execute .wrongOwner disjointTask [.first, .second, .first] (initial zeroCells)).first
    decide

theorem wrong_owner_independent_of_shared_resource_overlap :
    ImproperLocking (locking (step .wrongOwner) disjointTask) (initial zeroCells) ∧
    ¬ ImproperSynchronization (protocol (step .wrongOwner) disjointTask) (initial zeroCells) ∧
    ¬ MissingSynchronization (protocol (step .wrongOwner) disjointTask) (initial zeroCells) ∧
    ¬ IncorrectSynchronization (protocol (step .wrongOwner) disjointTask) (initial zeroCells) :=
  ⟨wrong_owner_lock_contract, no_shared_resources _ _ _ (by intro resource; cases resource <;> decide)⟩

theorem blocked_acquire_is_not_successful_locking :
    (step .reference sharedTask .second (execute .reference sharedTask [.first] (initial zeroCells))).1 = .blocked ∧
    (execute .reference sharedTask [.first, .second] (initial zeroCells)).second.attempted = true ∧
    (execute .reference sharedTask [.first, .second] (initial zeroCells)).second.used = false ∧
    ¬ (history (execute .reference sharedTask [.first, .second] (initial zeroCells))).acquired .primary 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

theorem critical_intervals_are_actual :
    (execute .reference sharedTask serial (initial zeroCells)).first.opened = some 0 ∧
    (execute .reference sharedTask serial (initial zeroCells)).first.closed = some 2 ∧
    (execute .reference sharedTask serial (initial zeroCells)).second.opened = some 3 ∧
    (execute .reference sharedTask serial (initial zeroCells)).second.closed = some 5 ∧
    (execute .missing sharedTask interleaved (initial zeroCells)).first.opened = some 0 ∧
    (execute .missing sharedTask interleaved (initial zeroCells)).second.opened = some 1 ∧
    (execute .missing sharedTask interleaved (initial zeroCells)).conflicts.primary = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem different_resources_can_be_active_together :
    (execute .reference disjointTask [.first, .second] (initial zeroCells)).first.active = some .primary ∧
    (execute .reference disjointTask [.first, .second] (initial zeroCells)).second.active = some .secondary ∧
    (execute .reference disjointTask interleaved (initial zeroCells)).cells = ⟨1, 1⟩ ∧
    (execute .reference disjointTask interleaved (initial zeroCells)).conflicts = ⟨false, false⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem nonexclusive_sharing_not_reported (operation : StepOperation) (cells : Cells) :
    ¬ ImproperSynchronization (protocol operation ordinaryTask) (initial cells) ∧
    ¬ MissingSynchronization (protocol operation ordinaryTask) (initial cells) ∧
    ¬ IncorrectSynchronization (protocol operation ordinaryTask) (initial cells) :=
  no_coordination_requirement _ _ _ (by intro resource; cases resource <;> rfl)

theorem one_participant_not_concurrent (operation : StepOperation) (cells : Cells) :
    ¬ ImproperSynchronization (protocol operation oneParticipant) (initial cells) ∧
    ¬ MissingSynchronization (protocol operation oneParticipant) (initial cells) ∧
    ¬ IncorrectSynchronization (protocol operation oneParticipant) (initial cells) :=
  no_shared_resources _ _ _ (by intro resource; simp [Task.shared])

theorem atomic_all_safe (task cells) :
    ¬ ImproperSynchronization (protocol (step .atomic) task) (initial cells) ∧
    ¬ ImproperLocking (locking (step .atomic) task) (initial cells) ∧
    ¬ MissingSynchronization (protocol (step .atomic) task) (initial cells) ∧
    ¬ IncorrectSynchronization (protocol (step .atomic) task) (initial cells) := atomic_all_weaknesses_excluded task cells

theorem atomic_single_step_effects :
    (execute .atomic sharedTask [.first, .second] (initial zeroCells)).cells.primary = 2 ∧
    (execute .atomic sharedTask [.first, .second] (initial zeroCells)).first.phase = .ended ∧
    (execute .atomic sharedTask [.first, .second] (initial zeroCells)).second.phase = .ended ∧
    (execute .atomic sharedTask [.first, .second] (initial zeroCells)).first.held = none := ⟨rfl, rfl, rfl, rfl⟩

theorem empty_schedule_does_not_complete_participants :
    perform .reference (some request) [] [] = ⟨.executed (initial zeroCells), []⟩ ∧
    (initial zeroCells).first.phase = .start ∧ (initial zeroCells).second.used = false := ⟨rfl, rfl, rfl⟩

theorem unknown_request_is_audited (mode schedule history) :
    perform mode none schedule history =
      ⟨.error .unknownRequest none, history ++ [⟨none, none, none, .error .unknownRequest⟩]⟩ := rfl

theorem all_runtime_history_preserved (mode available schedule history) :
    ∃ suffix, (perform mode available schedule history).audit = history ++ suffix :=
  perform_preserves_history mode available schedule history

theorem unsupported_actor_is_audited (mode history) :
    perform mode (some request) [2] history =
      ⟨.error .unsupportedActor (some (initial zeroCells)), history ++ [⟨some 50, some 0, none, .error .unsupportedActor⟩]⟩ := rfl

theorem unsupported_primitive_is_audited (history) :
    (perform .unsupported (some request) [0] history).outcome =
      .error .unsupportedPrimitive (some (step .unsupported sharedTask .first (initial zeroCells)).2) ∧
    (perform .unsupported (some request) [0] history).audit =
      history ++ [⟨some 50, some 0, some .first, .error .unsupportedPrimitive⟩] := ⟨rfl, rfl⟩

theorem wrong_owner_error_and_state_retained (history) :
    (perform .wrongOwner (some wrongOwnerRequest) [0, 1, 0] history).outcome =
      .error .wrongOwner (some (execute .wrongOwner disjointTask [.first, .second, .first] (initial zeroCells))) := rfl

theorem every_halted_step_preserves_actual_state (mode task actor state reason)
    (halted : state.failure = some reason) : step mode task actor state = (.error reason, state) :=
  halted_step_has_no_effect mode task actor state reason halted

theorem first_error_prevents_later_scheduled_access :
    (execute .reference oneParticipant [.second, .first, .first, .first] (initial zeroCells)).first.used = false ∧
    (execute .reference oneParticipant [.second, .first, .first, .first] (initial zeroCells)).cells = zeroCells ∧
    (execute .reference oneParticipant [.second, .first, .first, .first] (initial zeroCells)).clock = 1 ∧
    (execute .reference oneParticipant [.second, .first, .first, .first] (initial zeroCells)).trace.length = 1 ∧
    (perform .reference (some { request with task := oneParticipant }) [1, 0, 0, 0] []).outcome =
      .error .inactiveParticipant (some (execute .reference oneParticipant [.second] (initial zeroCells))) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem unsupported_program_phase_is_an_error :
    (step .reference sharedTask .first { initial zeroCells with first := { fresh with phase := .releasedEarly } }).1 =
      .error .unsupportedPrimitive ∧
    (step .atomic sharedTask .first { initial zeroCells with first := { fresh with phase := .inside } }).1 =
      .error .unsupportedPrimitive := ⟨rfl, rfl⟩

theorem every_analysis_error_is_retained (occurrence : Nat) (reason : ObservationFailure)
    (history : List (Nat × ObservationAudit)) :
    (audited (α := Unit) occurrence (.error reason) history).2 = history ++ [(occurrence, .error reason)] := rfl

theorem unknown_inputs_are_distinct :
    interpretRequest none = .error .unknownRequest ∧
    interpretRequest (some ⟨50, none, some zeroCells⟩) = .error .unknownTask ∧
    interpretRequest (some ⟨50, some sharedTask, none⟩) = .error .unknownCells ∧
    interpretRequest (some ⟨50, some sharedTask, some zeroCells⟩) = .ok request := ⟨rfl, rfl, rfl, rfl⟩

theorem observed_request_occurrence_bound (history) :
    observeRequest 50 (some ⟨51, some sharedTask, some zeroCells⟩) history =
      ⟨.error .requestMismatch, history ++ [(50, .error .requestMismatch)]⟩ ∧
    observeRequest 50 (some ⟨50, some sharedTask, some zeroCells⟩) history =
      ⟨.ok request, history ++ [(50, .observed)]⟩ := ⟨rfl, rfl⟩

theorem unknown_execution_is_not_safe_empty_run (history) :
    observeExecution .reference request rawSerial [] none history =
      ⟨.error .unknownOutput, history ++ [(50, .error .unknownOutput)]⟩ ∧
    observeExecution .reference request rawSerial [] (some ⟨request, rawSerial, none⟩) history =
      ⟨.error .unknownState, history ++ [(50, .error .unknownState)]⟩ := ⟨rfl, rfl⟩

theorem actual_closed_execution_observation_accepted :
    interpretExecution .reference request rawSerial []
      (some ⟨request, rawSerial, some (perform .reference (some request) rawSerial [])⟩) =
      .ok (perform .reference (some request) rawSerial []) := by simp [interpretExecution]

theorem foreign_context_and_schedule_refused :
    interpretExecution .reference request rawSerial []
      (some ⟨{ request with occurrence := 51 }, rawSerial, some (perform .reference (some request) rawSerial [])⟩) =
      .error .requestMismatch ∧
    interpretExecution .reference request rawSerial []
      (some ⟨request, [], some (perform .reference (some request) rawSerial [])⟩) = .error .requestMismatch := ⟨rfl, rfl⟩

theorem invented_effects_and_lock_labels_refused :
    interpretExecution .reference request rawSerial []
      (some ⟨request, rawSerial, some ⟨.executed (initial zeroCells), []⟩⟩) = .error .executionMismatch ∧
    interpretExecution .reference request rawSerial []
      (some ⟨request, rawSerial, some (perform .differentLocks (some request) rawSerial [])⟩) = .error .executionMismatch := ⟨rfl, rfl⟩

end CWE.SynchronizationExamples
