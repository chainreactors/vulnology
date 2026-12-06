import Vulnology.CWE.LockProgressInterpretation

/-! Concrete witnesses and boundary controls for the closed operation language.
All ownership, counts, pool values, waits and records below are actual results
of the interpreter, not observation axioms or externally reported labels. -/
namespace CWE.LockProgressExamples

open LockProgressRuntime LockProgressInterpretation

abbrev zeroCells : Cells := ⟨0, 0⟩
abbrev request : Request := orderedRequest zeroCells 91
abbrev poolTask : Task := { mutexTask with primaryMechanism := .countingPool, primaryCapacity := 2 }
abbrev poolRequest : Request := { request with task := poolTask }
abbrev noncriticalRequest : Request :=
  { request with task := { mutexTask with primaryCritical := false, secondaryCritical := false } }
abbrev roundsAllowance : Allowance := ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩
abbrev roundsRequest : Request := { request with allowance := roundsAllowance }
abbrev circularSchedule : List Actor := [.first, .second, .first, .second]
abbrev rawCircular : List Nat := [0, 1, 0, 1]
abbrev serial : List Actor := [.first, .first, .first, .first, .first,
  .second, .second, .second, .second, .second]
abbrev rawSerial : List Nat := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
def circularState : Machine := execute .circular request circularSchedule (initial request)
def doubleLockState : Machine := execute .doubleAcquire request [.first, .first] (initial request)
def doubleUnlockState : Machine := execute .doubleRelease request [.first, .first, .first] (initial request)
def poolLockState : Machine := execute .poolDoubleAcquire poolRequest [.first, .first] (initial poolRequest)
def poolUnlockState : Machine := execute .poolDoubleRelease poolRequest [.first, .first, .first] (initial poolRequest)
def foreignPoolUnlockState : Machine := execute .poolDoubleRelease poolRequest
  [.first, .first, .second, .second, .second] (initial poolRequest)
def contendedPoolUnlockState : Machine := execute .poolDoubleRelease poolRequest
  [.first, .second, .first, .first] (initial poolRequest)

theorem circular_state_is_real_wait :
    circularState.first.cursor = 1 ∧ circularState.second.cursor = 1 ∧
    circularState.first.waiting = some .secondary ∧ circularState.second.waiting = some .primary ∧
    owns circularState .first .primary ∧ owns circularState .second .secondary ∧
    (step .circular request .first circularState).1 = .blocked ∧
    (step .circular request .second circularState).1 = .blocked :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem circular_is_deadlock :
    Deadlock (progress (step .circular) .circular request) (initial request) := by
  refine ⟨circularSchedule, circularState, execute_runs _ _ _ _, ?_⟩
  refine ⟨rfl, [.first, .second], by decide, by decide, ?_⟩
  intro actor member
  cases actor with
  | first =>
    refine ⟨⟨.second, .secondary, by simp, by decide, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨event, after, same, moved, advanced⟩
    change event = .first at same
    subst event
    have blocked := circular_state_is_real_wait.2.2.2.2.2.2.1
    exact SynchronizationRuntime.Status.noConfusion (blocked.symm.trans advanced)
  | second =>
    refine ⟨⟨.first, .primary, by simp, by decide, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨event, after, same, moved, advanced⟩
    change event = .second at same
    subst event
    have blocked := circular_state_is_real_wait.2.2.2.2.2.2.2
    exact SynchronizationRuntime.Status.noConfusion (blocked.symm.trans advanced)

theorem noncritical_circular_is_deadlock :
    Deadlock (progress (step .circular) .circular noncriticalRequest) (initial noncriticalRequest) :=
  circular_is_deadlock

theorem noncritical_duplicate_calls_are_not_764_or_765 :
    ¬ MultipleLocks (accounting (step .doubleAcquire) noncriticalRequest) (initial noncriticalRequest) ∧
    ¬ MultipleUnlocks (accounting (step .doubleRelease) noncriticalRequest) (initial noncriticalRequest) := by
  constructor
  all_goals rintro ⟨_, _, resource, _, _, _, critical, _, _⟩
  all_goals cases resource <;> cases critical

theorem circular_polls_are_not_new_calls :
    (execute .circular request (circularSchedule ++ [.first, .second, .first, .second])
      (initial request)).first.acquires.secondary = 1 ∧
    (execute .circular request (circularSchedule ++ [.first, .second, .first, .second])
      (initial request)).second.acquires.primary = 1 ∧
    (step .circular request .first circularState).2.first.cursor = 1 ∧
    ((step .circular request .first circularState).2.trace.getLast?.map Record.invoked) = some false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem one_way_contention_is_not_deadlock :
    let final := execute .ordered request [.first, .second] (initial request)
    final.second.waiting = some .primary ∧
      ¬ (progress (step .ordered) .ordered request).Deadlocked final := by
  refine ⟨rfl, ?_⟩
  intro deadlocked
  have unavailable := (two_actor_deadlocked _ _ deadlocked .first).2
  exact unavailable ⟨.first, (step .ordered request .first _).2, rfl, rfl, rfl⟩

theorem empty_schedule_is_not_deadlock :
    ¬ (progress (step .ordered) .ordered request).Deadlocked (execute .ordered request [] (initial request)) := by
  intro deadlocked
  have unavailable := (two_actor_deadlocked _ _ deadlocked .first).2
  exact unavailable ⟨.first, (step .ordered request .first _).2, rfl, rfl, rfl⟩

theorem unscheduled_enabled_actor_is_not_deadlocked :
    let final := execute .ordered request [.first, .first, .first, .first, .first, .first] (initial request)
    final.second.cursor = 0 ∧
      ¬ (progress (step .ordered) .ordered request).Deadlocked final := by
  refine ⟨rfl, ?_⟩
  intro deadlocked
  have unavailable := (two_actor_deadlocked _ _ deadlocked .second).2
  exact unavailable ⟨.second, (step .ordered request .second _).2, rfl, rfl, rfl⟩

theorem binary_duplicate_lock :
    MultipleLocks (accounting (step .doubleAcquire) request) (initial request) := by
  refine ⟨[.first, .first], doubleLockState, .primary, .first, execute_runs _ _ _ _, trivial, rfl, ?_, ?_⟩
  · decide
  · exact ⟨rfl, rfl⟩

theorem binary_duplicate_attempt_is_not_second_acquisition :
    doubleLockState.first.acquires.primary = 2 ∧
    doubleLockState.first.waiting = some .primary ∧ owns doubleLockState .first .primary ∧
    (doubleLockState.trace.getLast?.map (fun record => record.execution.status)) = some .blocked ∧
    (doubleLockState.trace.getLast?.bind (fun record => record.execution.acquired)) = none ∧
    (doubleLockState.trace.getLast?.bind Record.anomaly) = some .duplicateSelfLock :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem self_lock_is_not_multi_participant_deadlock :
    ¬ (progress (step .doubleAcquire) .doubleAcquire request).Deadlocked doubleLockState := by
  intro deadlocked
  obtain ⟨⟨holder, resource, _, _, ⟨_, waiting⟩, _, _⟩, _⟩ := two_actor_deadlocked _ _ deadlocked .second
  change (none : Option Resource) = some resource at waiting
  cases waiting

theorem binary_duplicate_unlock :
    MultipleUnlocks (accounting (step .doubleRelease) request) (initial request) := by
  refine ⟨[.first, .first, .first], doubleUnlockState, .primary, .first,
    execute_runs _ _ _ _, trivial, rfl, ?_, ?_⟩
  · decide
  · refine ⟨doubleUnlockState.trace[2], ?_, rfl, rfl, rfl, .wrongResource, rfl⟩
    exact List.getElem_mem _

theorem duplicate_unlock_retains_error_and_no_release :
    doubleUnlockState.failure = some .wrongResource ∧
    doubleUnlockState.first.releases.primary = 2 ∧
    (doubleUnlockState.trace.getLast?.map (fun record => record.execution.status)) = some (.error .wrongResource) ∧
    (doubleUnlockState.trace.getLast?.bind (fun record => record.execution.released)) = none ∧
    (doubleUnlockState.primaryMutex.first.held = none) ∧
    (perform .doubleRelease (some request) [0, 0, 0, 1] []).outcome =
      .error .wrongResource (some doubleUnlockState) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem resumed_halted_execution_does_not_reattribute_anomaly (history) :
    let halted := { doubleLockState with failure := some .unsupportedActor }
    (runSchedule .doubleAcquire request [2] doubleLockState []).outcome =
      .error .unsupportedActor (some halted) ∧
    runSchedule .doubleAcquire request [] halted history = ⟨.error .unsupportedActor (some halted), history⟩ ∧
    runSchedule .doubleAcquire request [1] halted history = ⟨.error .unsupportedActor (some halted), history⟩ ∧
    runSchedule .doubleAcquire request [2] halted history = ⟨.error .unsupportedActor (some halted), history⟩ ∧
    runSchedule .doubleRelease request [2] doubleUnlockState history =
      ⟨.error .wrongResource (some doubleUnlockState), history⟩ ∧
    (halted.trace.getLast?.bind Record.anomaly) = some .duplicateSelfLock ∧
    halted.trace = doubleLockState.trace :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pool_duplicate_acquire :
    MultipleLocks (accounting (step .poolDoubleAcquire) poolRequest) (initial poolRequest) := by
  refine ⟨[.first, .first], poolLockState, .primary, .first,
    execute_runs _ _ _ _, trivial, rfl, ?_, ?_⟩
  · decide
  · exact ⟨by decide, by decide⟩

theorem pool_depletion_and_real_competitor_block :
    poolLockState.primaryPool.available = 0 ∧ poolLockState.primaryPool.firstHeld = 2 ∧
    poolLockState.first.acquires.primary = 2 ∧
    (step .poolDoubleAcquire poolRequest .second poolLockState).1 = .blocked ∧
    (step .poolDoubleAcquire poolRequest .second poolLockState).2.second.waiting = some .primary :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pool_duplicate_release :
    MultipleUnlocks (accounting (step .poolDoubleRelease) poolRequest) (initial poolRequest) := by
  refine ⟨[.first, .first, .first], poolUnlockState, .primary, .first,
    execute_runs _ _ _ _, trivial, rfl, ?_, ?_⟩
  · decide
  · exact ⟨by decide, rfl⟩

theorem pool_overpost_changes_real_capacity_and_logs_anomaly :
    poolUnlockState.primaryPool.available = 3 ∧ poolRequest.task.primaryCapacity = 2 ∧
    poolUnlockState.first.releases.primary = 2 ∧ poolUnlockState.primaryPool.firstHeld = 0 ∧
    (poolUnlockState.trace.getLast?.bind Record.anomaly) = some .poolOverCapacity ∧
    (poolUnlockState.trace.getLast?.bind (fun record => record.execution.released)) = none ∧
    (perform .poolDoubleRelease (some poolRequest) [0, 0, 0] []).audit.getLast?.bind Audit.anomaly = some .poolOverCapacity :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pool_overpost_is_attributed_to_actual_actor :
    foreignPoolUnlockState.primaryPool.available = 3 ∧
    foreignPoolUnlockState.first.releases.primary = 1 ∧
    ¬ releaseUnexpected poolRequest foreignPoolUnlockState .primary .first ∧
    releaseUnexpected poolRequest foreignPoolUnlockState .primary .second := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change ¬ ((2 : Nat) < 3 ∧ false = true)
    decide
  · exact ⟨by decide, rfl⟩

theorem pool_unowned_post_is_visible_while_competitor_holds :
    contendedPoolUnlockState.primaryPool.available = poolRequest.task.primaryCapacity ∧
    contendedPoolUnlockState.primaryPool.secondHeld = 1 ∧
    contendedPoolUnlockState.first.releases.primary = 2 ∧
    (contendedPoolUnlockState.trace.getLast?.bind Record.anomaly) = some .poolOverCapacity ∧
    (contendedPoolUnlockState.trace.getLast?.bind (fun record => record.execution.released)) = none ∧
    releaseUnexpected poolRequest contendedPoolUnlockState .primary .first :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

theorem approved_two_rounds_are_not_excess_calls :
    let final := execute .twoRounds roundsRequest [.first, .first, .first, .first] (initial roundsRequest)
    final.first.acquires.primary = 2 ∧ final.first.releases.primary = 2 ∧
      ¬ (roundsRequest.allowance.acquire .primary .first < final.first.acquires.primary) ∧
      ¬ (roundsRequest.allowance.release .primary .first < final.first.releases.primary) ∧
      final.first.cursor = 4 ∧ final.primaryMutex.first.held = none := by
  exact ⟨rfl, rfl, by decide, by decide, rfl, rfl⟩

theorem counts_alone_are_not_764 {State Event : Type}
    (p : LockCallAccounting State Event Resource Actor) (initial : State)
    (noUnexpected : ∀ state resource actor, ¬ p.unexpectedAcquire state resource actor) :
    ¬ MultipleLocks p initial := by
  rintro ⟨events, final, resource, actor, _, _, _, _, unexpected⟩
  exact noUnexpected final resource actor unexpected

theorem counts_alone_are_not_765 {State Event : Type}
    (p : LockCallAccounting State Event Resource Actor) (initial : State)
    (noUnexpected : ∀ state resource actor, ¬ p.unexpectedRelease state resource actor) :
    ¬ MultipleUnlocks p initial := by
  rintro ⟨events, final, resource, actor, _, _, _, _, unexpected⟩
  exact noUnexpected final resource actor unexpected

theorem unknown_request_is_retained (mode schedule history) :
    perform mode none schedule history = ⟨.error .unknownRequest none,
      history ++ [⟨⟨none, none, none, .error .unknownRequest⟩, none, none⟩]⟩ := rfl

theorem unsupported_actor_is_retained (history) :
    perform .ordered (some request) [2] history = ⟨.error .unsupportedActor (some { initial request with failure := some .unsupportedActor }),
      history ++ [⟨⟨some 91, some 0, none, .error .unsupportedActor⟩, none, none⟩]⟩ := rfl

theorem unsupported_pool_write_is_not_mutex_write :
    (step .ordered poolRequest .first
      ((step .ordered poolRequest .first ((step .ordered poolRequest .first (initial poolRequest)).2)).2)).1 =
      .error .unsupportedPrimitive := rfl

theorem unsupported_command_is_retained (history) :
    ∃ final, (perform .unsupported (some request) [0, 1] history).outcome =
      .error .unsupportedPrimitive (some final) ∧ final.failure = some .unsupportedPrimitive ∧
      final.clock = 1 ∧ final.second.cursor = 0 ∧
      (perform .unsupported (some request) [0, 1] history).audit = history ++
        [⟨⟨some 91, some 0, some .first, .error .unsupportedPrimitive⟩, some (.unsupported 99), none⟩] :=
  ⟨(step .unsupported request .first (initial request)).2, rfl, rfl, rfl, rfl, rfl⟩

theorem every_halted_execution_retains_partial_state (mode request actor schedule state history reason)
    (halted : state.failure = some reason) :
    step mode request actor state = (.error reason, state) ∧
    runSchedule mode request schedule state history = ⟨.error reason (some state), history⟩ :=
  ⟨halted_step_has_no_effect mode request actor state reason halted,
    halted_schedule_has_no_effect mode request schedule state history reason halted⟩

theorem every_runtime_history_is_preserved (mode available schedule history) :
    ∃ suffix, (perform mode available schedule history).audit = history ++ suffix :=
  perform_preserves_history mode available schedule history

theorem every_analysis_error_is_retained (occurrence reason history) :
    (SynchronizationRuntime.audited (α := Unit) occurrence (.error reason) history).2 =
      history ++ [(occurrence, .error reason)] := rfl

theorem unknown_inputs_are_distinct :
    interpretRequest none = .error .unknownRequest ∧
    interpretRequest (some ⟨91, none, some zeroCells⟩) = .error .unknownTask ∧
    interpretRequest (some ⟨91, some ⟨mutexTask, onceAllowance⟩, none⟩) = .error .unknownCells :=
  ⟨rfl, rfl, rfl⟩

theorem observed_occurrence_is_bound (history) :
    observeRequest 92 (some ⟨91, some ⟨mutexTask, onceAllowance⟩, some zeroCells⟩) history =
      (.error .requestMismatch, history ++ [(92, .error .requestMismatch)]) := rfl

theorem unknown_output_is_not_a_safe_execution (history) :
    observeExecution .ordered request [] [] none history =
      (.error .unknownOutput, history ++ [(91, .error .unknownOutput)]) := rfl

theorem foreign_budget_is_refused :
    interpretExecution .ordered request [] []
      (some ⟨roundsRequest, [], some (perform .ordered (some request) [] [])⟩) = .error .requestMismatch := rfl

theorem correct_execution_observation (mode request schedule runtimeHistory analysisHistory) :
    observeExecution mode request schedule runtimeHistory
      (some ⟨request, schedule, some (perform mode (some request) schedule runtimeHistory)⟩) analysisHistory =
      (.ok (perform mode (some request) schedule runtimeHistory),
        analysisHistory ++ [(request.occurrence, .observed)]) := by
  simp [observeExecution, interpretExecution, SynchronizationRuntime.audited]

end CWE.LockProgressExamples
