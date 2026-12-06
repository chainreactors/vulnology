import VulnologyExamples.LockProgressExamples

namespace VulnologyTests.Proofs.LockProgressExamples

theorem lock_progress_circular_state_is_real_wait : (
CWE.LockProgressExamples.circularState.first.cursor = 1 ∧
  CWE.LockProgressExamples.circularState.second.cursor = 1 ∧
    CWE.LockProgressExamples.circularState.first.waiting = some CWE.SynchronizationRuntime.Resource.secondary ∧
      CWE.LockProgressExamples.circularState.second.waiting = some CWE.SynchronizationRuntime.Resource.primary ∧
        CWE.LockProgressInterpretation.owns CWE.LockProgressExamples.circularState
            CWE.SynchronizationRuntime.Actor.first CWE.SynchronizationRuntime.Resource.primary ∧
          CWE.LockProgressInterpretation.owns CWE.LockProgressExamples.circularState
              CWE.SynchronizationRuntime.Actor.second CWE.SynchronizationRuntime.Resource.secondary ∧
            (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.circular CWE.LockProgressExamples.request
                    CWE.SynchronizationRuntime.Actor.first CWE.LockProgressExamples.circularState).fst =
                CWE.SynchronizationRuntime.Status.blocked ∧
              (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.circular CWE.LockProgressExamples.request
                    CWE.SynchronizationRuntime.Actor.second CWE.LockProgressExamples.circularState).fst =
                CWE.SynchronizationRuntime.Status.blocked
) :=
@CWE.LockProgressExamples.circular_state_is_real_wait

theorem lock_progress_circular_is_deadlock : (
CWE.Deadlock
  (CWE.LockProgressInterpretation.progress (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.circular)
    CWE.LockProgressRuntime.Mode.circular CWE.LockProgressExamples.request)
  (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request)
) :=
@CWE.LockProgressExamples.circular_is_deadlock

theorem lock_progress_noncritical_circular_is_deadlock : (
CWE.Deadlock
  (CWE.LockProgressInterpretation.progress (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.circular)
    CWE.LockProgressRuntime.Mode.circular CWE.LockProgressExamples.noncriticalRequest)
  (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.noncriticalRequest)
) :=
@CWE.LockProgressExamples.noncritical_circular_is_deadlock

theorem lock_progress_noncritical_duplicate_calls_are_not_764_or_765 : (
¬CWE.MultipleLocks
      (CWE.LockProgressInterpretation.accounting
        (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.doubleAcquire)
        CWE.LockProgressExamples.noncriticalRequest)
      (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.noncriticalRequest) ∧
  ¬CWE.MultipleUnlocks
      (CWE.LockProgressInterpretation.accounting
        (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.doubleRelease)
        CWE.LockProgressExamples.noncriticalRequest)
      (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.noncriticalRequest)
) :=
@CWE.LockProgressExamples.noncritical_duplicate_calls_are_not_764_or_765

theorem lock_progress_circular_polls_are_not_new_calls : (
(CWE.LockProgressRuntime.execute
            CWE.LockProgressRuntime.Mode.circular CWE.LockProgressExamples.request
            (CWE.LockProgressExamples.circularSchedule ++
              [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second,
                CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second])
            (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request)).first.acquires.secondary =
    1 ∧
  (CWE.LockProgressRuntime.execute CWE.LockProgressRuntime.Mode.circular CWE.LockProgressExamples.request
              (CWE.LockProgressExamples.circularSchedule ++
                [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second,
                  CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second])
              (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request)).second.acquires.primary =
      1 ∧
    (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.circular CWE.LockProgressExamples.request
                CWE.SynchronizationRuntime.Actor.first CWE.LockProgressExamples.circularState).snd.first.cursor =
        1 ∧
      Option.map CWE.LockProgressRuntime.Record.invoked
          (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.circular CWE.LockProgressExamples.request
                  CWE.SynchronizationRuntime.Actor.first CWE.LockProgressExamples.circularState).snd.trace.getLast? =
        some false
) :=
@CWE.LockProgressExamples.circular_polls_are_not_new_calls

theorem lock_progress_one_way_contention_is_not_deadlock : (
let final :=
  CWE.LockProgressRuntime.execute CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.request
    [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
    (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request);
final.second.waiting = some CWE.SynchronizationRuntime.Resource.primary ∧
  ¬(CWE.LockProgressInterpretation.progress (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.ordered)
          CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.request).Deadlocked
      final
) :=
@CWE.LockProgressExamples.one_way_contention_is_not_deadlock

theorem lock_progress_empty_schedule_is_not_deadlock : (
¬(CWE.LockProgressInterpretation.progress
        (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.ordered) CWE.LockProgressRuntime.Mode.ordered
        CWE.LockProgressExamples.request).Deadlocked
    (CWE.LockProgressRuntime.execute CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.request []
      (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request))
) :=
@CWE.LockProgressExamples.empty_schedule_is_not_deadlock

theorem lock_progress_unscheduled_enabled_actor_is_not_deadlocked : (
let final :=
  CWE.LockProgressRuntime.execute CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.request
    [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first,
      CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first,
      CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first]
    (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request);
final.second.cursor = 0 ∧
  ¬(CWE.LockProgressInterpretation.progress (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.ordered)
          CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.request).Deadlocked
      final
) :=
@CWE.LockProgressExamples.unscheduled_enabled_actor_is_not_deadlocked

theorem lock_progress_binary_duplicate_lock : (
CWE.MultipleLocks
  (CWE.LockProgressInterpretation.accounting (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.doubleAcquire)
    CWE.LockProgressExamples.request)
  (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request)
) :=
@CWE.LockProgressExamples.binary_duplicate_lock

theorem lock_progress_binary_duplicate_attempt_is_not_second_acquisition : (
CWE.LockProgressExamples.doubleLockState.first.acquires.primary =
    2 ∧
  CWE.LockProgressExamples.doubleLockState.first.waiting = some CWE.SynchronizationRuntime.Resource.primary ∧
    CWE.LockProgressInterpretation.owns CWE.LockProgressExamples.doubleLockState CWE.SynchronizationRuntime.Actor.first
        CWE.SynchronizationRuntime.Resource.primary ∧
      Option.map (fun record => record.execution.status) CWE.LockProgressExamples.doubleLockState.trace.getLast? =
          some CWE.SynchronizationRuntime.Status.blocked ∧
        (CWE.LockProgressExamples.doubleLockState.trace.getLast?.bind fun record => record.execution.acquired) = none ∧
          CWE.LockProgressExamples.doubleLockState.trace.getLast?.bind CWE.LockProgressRuntime.Record.anomaly =
            some CWE.LockProgressRuntime.Anomaly.duplicateSelfLock
) :=
@CWE.LockProgressExamples.binary_duplicate_attempt_is_not_second_acquisition

theorem lock_progress_self_lock_is_not_multi_participant_deadlock : (
¬(CWE.LockProgressInterpretation.progress
        (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.doubleAcquire)
        CWE.LockProgressRuntime.Mode.doubleAcquire CWE.LockProgressExamples.request).Deadlocked
    CWE.LockProgressExamples.doubleLockState
) :=
@CWE.LockProgressExamples.self_lock_is_not_multi_participant_deadlock

theorem lock_progress_binary_duplicate_unlock : (
CWE.MultipleUnlocks
  (CWE.LockProgressInterpretation.accounting (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.doubleRelease)
    CWE.LockProgressExamples.request)
  (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request)
) :=
@CWE.LockProgressExamples.binary_duplicate_unlock

theorem lock_progress_duplicate_unlock_retains_error_and_no_release : (
CWE.LockProgressExamples.doubleUnlockState.failure =
    some CWE.SynchronizationRuntime.Failure.wrongResource ∧
  CWE.LockProgressExamples.doubleUnlockState.first.releases.primary = 2 ∧
    Option.map (fun record => record.execution.status) CWE.LockProgressExamples.doubleUnlockState.trace.getLast? =
        some (CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.wrongResource) ∧
      (CWE.LockProgressExamples.doubleUnlockState.trace.getLast?.bind fun record => record.execution.released) = none ∧
        CWE.LockProgressExamples.doubleUnlockState.primaryMutex.first.held = none ∧
          (CWE.LockProgressRuntime.perform CWE.LockProgressRuntime.Mode.doubleRelease
                (some CWE.LockProgressExamples.request) [0, 0, 0, 1] []).outcome =
            CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.wrongResource
              (some CWE.LockProgressExamples.doubleUnlockState)
) :=
@CWE.LockProgressExamples.duplicate_unlock_retains_error_and_no_release

theorem lock_progress_resumed_halted_execution_does_not_reattribute_anomaly : (
∀
  (history : List CWE.LockProgressRuntime.Audit),
  let halted :=
    let __src := CWE.LockProgressExamples.doubleLockState;
    { first := __src.first, second := __src.second, primaryMutex := __src.primaryMutex,
      secondaryMutex := __src.secondaryMutex, primaryPool := __src.primaryPool, secondaryPool := __src.secondaryPool,
      clock := __src.clock, trace := __src.trace, failure := some CWE.SynchronizationRuntime.Failure.unsupportedActor };
  (CWE.LockProgressRuntime.runSchedule CWE.LockProgressRuntime.Mode.doubleAcquire CWE.LockProgressExamples.request [2]
          CWE.LockProgressExamples.doubleLockState []).outcome =
      CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unsupportedActor (some halted) ∧
    CWE.LockProgressRuntime.runSchedule CWE.LockProgressRuntime.Mode.doubleAcquire CWE.LockProgressExamples.request []
          halted history =
        {
          outcome :=
            CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unsupportedActor (some halted),
          audit := history } ∧
      CWE.LockProgressRuntime.runSchedule CWE.LockProgressRuntime.Mode.doubleAcquire CWE.LockProgressExamples.request
            [1] halted history =
          {
            outcome :=
              CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unsupportedActor (some halted),
            audit := history } ∧
        CWE.LockProgressRuntime.runSchedule CWE.LockProgressRuntime.Mode.doubleAcquire CWE.LockProgressExamples.request
              [2] halted history =
            {
              outcome :=
                CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unsupportedActor (some halted),
              audit := history } ∧
          CWE.LockProgressRuntime.runSchedule CWE.LockProgressRuntime.Mode.doubleRelease
                CWE.LockProgressExamples.request [2] CWE.LockProgressExamples.doubleUnlockState history =
              {
                outcome :=
                  CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.wrongResource
                    (some CWE.LockProgressExamples.doubleUnlockState),
                audit := history } ∧
            halted.trace.getLast?.bind CWE.LockProgressRuntime.Record.anomaly =
                some CWE.LockProgressRuntime.Anomaly.duplicateSelfLock ∧
              halted.trace = CWE.LockProgressExamples.doubleLockState.trace
) :=
@CWE.LockProgressExamples.resumed_halted_execution_does_not_reattribute_anomaly

theorem lock_progress_pool_duplicate_acquire : (
CWE.MultipleLocks
  (CWE.LockProgressInterpretation.accounting
    (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.poolDoubleAcquire) CWE.LockProgressExamples.poolRequest)
  (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.poolRequest)
) :=
@CWE.LockProgressExamples.pool_duplicate_acquire

theorem lock_progress_pool_depletion_and_real_competitor_block : (
CWE.LockProgressExamples.poolLockState.primaryPool.available =
    0 ∧
  CWE.LockProgressExamples.poolLockState.primaryPool.firstHeld = 2 ∧
    CWE.LockProgressExamples.poolLockState.first.acquires.primary = 2 ∧
      (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.poolDoubleAcquire CWE.LockProgressExamples.poolRequest
              CWE.SynchronizationRuntime.Actor.second CWE.LockProgressExamples.poolLockState).fst =
          CWE.SynchronizationRuntime.Status.blocked ∧
        (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.poolDoubleAcquire
                  CWE.LockProgressExamples.poolRequest CWE.SynchronizationRuntime.Actor.second
                  CWE.LockProgressExamples.poolLockState).snd.second.waiting =
          some CWE.SynchronizationRuntime.Resource.primary
) :=
@CWE.LockProgressExamples.pool_depletion_and_real_competitor_block

theorem lock_progress_pool_duplicate_release : (
CWE.MultipleUnlocks
  (CWE.LockProgressInterpretation.accounting
    (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.poolDoubleRelease) CWE.LockProgressExamples.poolRequest)
  (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.poolRequest)
) :=
@CWE.LockProgressExamples.pool_duplicate_release

theorem lock_progress_pool_overpost_changes_real_capacity_and_logs_anomaly : (
CWE.LockProgressExamples.poolUnlockState.primaryPool.available =
    3 ∧
  CWE.LockProgressExamples.poolRequest.task.primaryCapacity = 2 ∧
    CWE.LockProgressExamples.poolUnlockState.first.releases.primary = 2 ∧
      CWE.LockProgressExamples.poolUnlockState.primaryPool.firstHeld = 0 ∧
        CWE.LockProgressExamples.poolUnlockState.trace.getLast?.bind CWE.LockProgressRuntime.Record.anomaly =
            some CWE.LockProgressRuntime.Anomaly.poolOverCapacity ∧
          (CWE.LockProgressExamples.poolUnlockState.trace.getLast?.bind fun record => record.execution.released) =
              none ∧
            (CWE.LockProgressRuntime.perform CWE.LockProgressRuntime.Mode.poolDoubleRelease
                        (some CWE.LockProgressExamples.poolRequest) [0, 0, 0] []).audit.getLast?.bind
                CWE.LockProgressRuntime.Audit.anomaly =
              some CWE.LockProgressRuntime.Anomaly.poolOverCapacity
) :=
@CWE.LockProgressExamples.pool_overpost_changes_real_capacity_and_logs_anomaly

theorem lock_progress_pool_overpost_is_attributed_to_actual_actor : (
CWE.LockProgressExamples.foreignPoolUnlockState.primaryPool.available =
    3 ∧
  CWE.LockProgressExamples.foreignPoolUnlockState.first.releases.primary = 1 ∧
    ¬CWE.LockProgressInterpretation.releaseUnexpected CWE.LockProgressExamples.poolRequest
          CWE.LockProgressExamples.foreignPoolUnlockState CWE.SynchronizationRuntime.Resource.primary
          CWE.SynchronizationRuntime.Actor.first ∧
      CWE.LockProgressInterpretation.releaseUnexpected CWE.LockProgressExamples.poolRequest
        CWE.LockProgressExamples.foreignPoolUnlockState CWE.SynchronizationRuntime.Resource.primary
        CWE.SynchronizationRuntime.Actor.second
) :=
@CWE.LockProgressExamples.pool_overpost_is_attributed_to_actual_actor

theorem lock_progress_pool_unowned_post_is_visible_while_competitor_holds : (
CWE.LockProgressExamples.contendedPoolUnlockState.primaryPool.available =
    CWE.LockProgressExamples.poolRequest.task.primaryCapacity ∧
  CWE.LockProgressExamples.contendedPoolUnlockState.primaryPool.secondHeld = 1 ∧
    CWE.LockProgressExamples.contendedPoolUnlockState.first.releases.primary = 2 ∧
      CWE.LockProgressExamples.contendedPoolUnlockState.trace.getLast?.bind CWE.LockProgressRuntime.Record.anomaly =
          some CWE.LockProgressRuntime.Anomaly.poolOverCapacity ∧
        (CWE.LockProgressExamples.contendedPoolUnlockState.trace.getLast?.bind fun record =>
              record.execution.released) =
            none ∧
          CWE.LockProgressInterpretation.releaseUnexpected CWE.LockProgressExamples.poolRequest
            CWE.LockProgressExamples.contendedPoolUnlockState CWE.SynchronizationRuntime.Resource.primary
            CWE.SynchronizationRuntime.Actor.first
) :=
@CWE.LockProgressExamples.pool_unowned_post_is_visible_while_competitor_holds

theorem lock_progress_approved_two_rounds_are_not_excess_calls : (
let final :=
  CWE.LockProgressRuntime.execute CWE.LockProgressRuntime.Mode.twoRounds CWE.LockProgressExamples.roundsRequest
    [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first,
      CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first]
    (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.roundsRequest);
final.first.acquires.primary = 2 ∧
  final.first.releases.primary = 2 ∧
    ¬CWE.LockProgressExamples.roundsRequest.allowance.acquire CWE.SynchronizationRuntime.Resource.primary
            CWE.SynchronizationRuntime.Actor.first <
          final.first.acquires.primary ∧
      ¬CWE.LockProgressExamples.roundsRequest.allowance.release CWE.SynchronizationRuntime.Resource.primary
              CWE.SynchronizationRuntime.Actor.first <
            final.first.releases.primary ∧
        final.first.cursor = 4 ∧ final.primaryMutex.first.held = none
) :=
@CWE.LockProgressExamples.approved_two_rounds_are_not_excess_calls

theorem lock_progress_counts_alone_are_not_764 : (
∀ {State Event : Type}
  (p : CWE.LockCallAccounting State Event CWE.LockProgressRuntime.Resource CWE.LockProgressRuntime.Actor)
  (initial : State),
  (∀ (state : State) (resource : CWE.LockProgressRuntime.Resource) (actor : CWE.LockProgressRuntime.Actor),
      ¬p.unexpectedAcquire state resource actor) →
    ¬CWE.MultipleLocks p initial
) :=
by intro State Event p initial noUnexpected; exact CWE.LockProgressExamples.counts_alone_are_not_764 p initial noUnexpected

theorem lock_progress_counts_alone_are_not_765 : (
∀ {State Event : Type}
  (p : CWE.LockCallAccounting State Event CWE.LockProgressRuntime.Resource CWE.LockProgressRuntime.Actor)
  (initial : State),
  (∀ (state : State) (resource : CWE.LockProgressRuntime.Resource) (actor : CWE.LockProgressRuntime.Actor),
      ¬p.unexpectedRelease state resource actor) →
    ¬CWE.MultipleUnlocks p initial
) :=
by intro State Event p initial noUnexpected; exact CWE.LockProgressExamples.counts_alone_are_not_765 p initial noUnexpected

theorem lock_progress_unknown_request_is_retained : (
∀ (mode : CWE.LockProgressRuntime.Mode) (schedule : List Nat)
  (history : List CWE.LockProgressRuntime.Audit),
  CWE.LockProgressRuntime.perform mode none schedule history =
    { outcome := CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unknownRequest none,
      audit :=
        history ++
          [{
              execution :=
                { occurrence := none, tick := none, actor := none,
                  status := CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.unknownRequest },
              command := none, anomaly := none }] }
) :=
@CWE.LockProgressExamples.unknown_request_is_retained

theorem lock_progress_unsupported_actor_is_retained : (
∀ (history : List CWE.LockProgressRuntime.Audit),
  CWE.LockProgressRuntime.perform CWE.LockProgressRuntime.Mode.ordered (some CWE.LockProgressExamples.request) [2]
      history =
    {
      outcome :=
        CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unsupportedActor
          (some
            (let __src := CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request;
            { first := __src.first, second := __src.second, primaryMutex := __src.primaryMutex,
              secondaryMutex := __src.secondaryMutex, primaryPool := __src.primaryPool,
              secondaryPool := __src.secondaryPool, clock := __src.clock, trace := __src.trace,
              failure := some CWE.SynchronizationRuntime.Failure.unsupportedActor })),
      audit :=
        history ++
          [{
              execution :=
                { occurrence := some 91, tick := some 0, actor := none,
                  status :=
                    CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.unsupportedActor },
              command := none, anomaly := none }] }
) :=
@CWE.LockProgressExamples.unsupported_actor_is_retained

theorem lock_progress_unsupported_pool_write_is_not_mutex_write : (
(CWE.LockProgressRuntime.step
      CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.poolRequest CWE.SynchronizationRuntime.Actor.first
      (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.poolRequest
          CWE.SynchronizationRuntime.Actor.first
          (CWE.LockProgressRuntime.step CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.poolRequest
              CWE.SynchronizationRuntime.Actor.first
              (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.poolRequest)).snd).snd).fst =
  CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.unsupportedPrimitive
) :=
@CWE.LockProgressExamples.unsupported_pool_write_is_not_mutex_write

theorem lock_progress_unsupported_command_is_retained : (
∀ (history : List CWE.LockProgressRuntime.Audit),
  ∃ final,
    (CWE.LockProgressRuntime.perform CWE.LockProgressRuntime.Mode.unsupported (some CWE.LockProgressExamples.request)
            [0, 1] history).outcome =
        CWE.LockProgressRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unsupportedPrimitive (some final) ∧
      final.failure = some CWE.SynchronizationRuntime.Failure.unsupportedPrimitive ∧
        final.clock = 1 ∧
          final.second.cursor = 0 ∧
            (CWE.LockProgressRuntime.perform CWE.LockProgressRuntime.Mode.unsupported
                  (some CWE.LockProgressExamples.request) [0, 1] history).audit =
              history ++
                [{
                    execution :=
                      { occurrence := some 91, tick := some 0, actor := some CWE.SynchronizationRuntime.Actor.first,
                        status :=
                          CWE.SynchronizationRuntime.Status.error
                            CWE.SynchronizationRuntime.Failure.unsupportedPrimitive },
                    command := some (CWE.LockProgressRuntime.Command.unsupported 99), anomaly := none }]
) :=
@CWE.LockProgressExamples.unsupported_command_is_retained

theorem lock_progress_every_halted_execution_retains_partial_state : (
∀ (mode : CWE.LockProgressRuntime.Mode)
  (request : CWE.LockProgressRuntime.Request) (actor : CWE.LockProgressRuntime.Actor) (schedule : List Nat)
  (state : CWE.LockProgressRuntime.Machine) (history : List CWE.LockProgressRuntime.Audit)
  (reason : CWE.SynchronizationRuntime.Failure),
  state.failure = some reason →
    CWE.LockProgressRuntime.step mode request actor state = (CWE.SynchronizationRuntime.Status.error reason, state) ∧
      CWE.LockProgressRuntime.runSchedule mode request schedule state history =
        { outcome := CWE.LockProgressRuntime.Outcome.error reason (some state), audit := history }
) :=
@CWE.LockProgressExamples.every_halted_execution_retains_partial_state

theorem lock_progress_every_runtime_history_is_preserved : (
∀ (mode : CWE.LockProgressRuntime.Mode)
  (available : Option CWE.LockProgressRuntime.Request) (schedule : List Nat)
  (history : List CWE.LockProgressRuntime.Audit),
  ∃ suffix, (CWE.LockProgressRuntime.perform mode available schedule history).audit = history ++ suffix
) :=
@CWE.LockProgressExamples.every_runtime_history_is_preserved

theorem lock_progress_every_analysis_error_is_retained : (
∀ (occurrence : Nat) (reason : CWE.SynchronizationRuntime.ObservationFailure) (history : List (Nat × CWE.SynchronizationRuntime.ObservationAudit)), (CWE.SynchronizationRuntime.audited (α := Unit) occurrence (.error reason) history).2 = history ++ [(occurrence, .error reason)]
) :=
@CWE.LockProgressExamples.every_analysis_error_is_retained

theorem lock_progress_unknown_inputs_are_distinct : (
CWE.LockProgressRuntime.interpretRequest none =
    Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownRequest ∧
  CWE.LockProgressRuntime.interpretRequest
        (some { occurrence := 91, task := none, cells := some CWE.LockProgressExamples.zeroCells }) =
      Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownTask ∧
    CWE.LockProgressRuntime.interpretRequest
        (some
          { occurrence := 91,
            task :=
              some { task := CWE.LockProgressRuntime.mutexTask, allowance := CWE.LockProgressRuntime.onceAllowance },
            cells := none }) =
      Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownCells
) :=
@CWE.LockProgressExamples.unknown_inputs_are_distinct

theorem lock_progress_observed_occurrence_is_bound : (
∀
  (history : List (Nat × CWE.LockProgressRuntime.ObservationAudit)),
  CWE.LockProgressRuntime.observeRequest 92
      (some
        { occurrence := 91,
          task :=
            some { task := CWE.LockProgressRuntime.mutexTask, allowance := CWE.LockProgressRuntime.onceAllowance },
          cells := some CWE.LockProgressExamples.zeroCells })
      history =
    (Except.error CWE.SynchronizationRuntime.ObservationFailure.requestMismatch,
      history ++
        [(92,
            CWE.SynchronizationRuntime.ObservationAudit.error
              CWE.SynchronizationRuntime.ObservationFailure.requestMismatch)])
) :=
@CWE.LockProgressExamples.observed_occurrence_is_bound

theorem lock_progress_unknown_output_is_not_a_safe_execution : (
∀
  (history : List (Nat × CWE.LockProgressRuntime.ObservationAudit)),
  CWE.LockProgressRuntime.observeExecution CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.request [] []
      none history =
    (Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownOutput,
      history ++
        [(91,
            CWE.SynchronizationRuntime.ObservationAudit.error
              CWE.SynchronizationRuntime.ObservationFailure.unknownOutput)])
) :=
@CWE.LockProgressExamples.unknown_output_is_not_a_safe_execution

theorem lock_progress_foreign_budget_is_refused : (
CWE.LockProgressRuntime.interpretExecution
    CWE.LockProgressRuntime.Mode.ordered CWE.LockProgressExamples.request [] []
    (some
      { request := CWE.LockProgressExamples.roundsRequest, schedule := [],
        output :=
          some
            (CWE.LockProgressRuntime.perform CWE.LockProgressRuntime.Mode.ordered
              (some CWE.LockProgressExamples.request) [] []) }) =
  Except.error CWE.SynchronizationRuntime.ObservationFailure.requestMismatch
) :=
@CWE.LockProgressExamples.foreign_budget_is_refused

theorem lock_progress_correct_execution_observation : (
∀ (mode : CWE.LockProgressRuntime.Mode)
  (request : CWE.LockProgressRuntime.Request) (schedule : List Nat)
  (runtimeHistory : List CWE.LockProgressRuntime.Audit)
  (analysisHistory : List (Nat × CWE.LockProgressRuntime.ObservationAudit)),
  CWE.LockProgressRuntime.observeExecution mode request schedule runtimeHistory
      (some
        { request := request, schedule := schedule,
          output := some (CWE.LockProgressRuntime.perform mode (some request) schedule runtimeHistory) })
      analysisHistory =
    (Except.ok (CWE.LockProgressRuntime.perform mode (some request) schedule runtimeHistory),
      analysisHistory ++ [(request.occurrence, CWE.SynchronizationRuntime.ObservationAudit.observed)])
) :=
@CWE.LockProgressExamples.correct_execution_observation

end VulnologyTests.Proofs.LockProgressExamples
