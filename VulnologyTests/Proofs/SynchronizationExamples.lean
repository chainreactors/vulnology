import VulnologyExamples.SynchronizationExamples

namespace VulnologyTests.Proofs.SynchronizationExamples

theorem synchronization_reference_all_no_662 : (
∀ (task : CWE.SynchronizationRuntime.Task)
  (cells : CWE.SynchronizationRuntime.Cells),
  ¬CWE.ImproperSynchronization
      (CWE.SynchronizationInterpretation.protocol
        (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.reference) task)
      (CWE.SynchronizationRuntime.initial cells)
) :=
@CWE.SynchronizationExamples.reference_all_no_662

theorem synchronization_reference_all_no_667 : (
∀ (task : CWE.SynchronizationRuntime.Task)
  (cells : CWE.SynchronizationRuntime.Cells),
  ¬CWE.ImproperLocking
      (CWE.SynchronizationInterpretation.locking
        (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.reference) task)
      (CWE.SynchronizationRuntime.initial cells)
) :=
@CWE.SynchronizationExamples.reference_all_no_667

theorem synchronization_reference_all_no_820 : (
∀ (task : CWE.SynchronizationRuntime.Task)
  (cells : CWE.SynchronizationRuntime.Cells),
  ¬CWE.MissingSynchronization
      (CWE.SynchronizationInterpretation.protocol
        (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.reference) task)
      (CWE.SynchronizationRuntime.initial cells)
) :=
@CWE.SynchronizationExamples.reference_all_no_820

theorem synchronization_reference_all_no_821 : (
∀ (task : CWE.SynchronizationRuntime.Task)
  (cells : CWE.SynchronizationRuntime.Cells),
  ¬CWE.IncorrectSynchronization
      (CWE.SynchronizationInterpretation.protocol
        (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.reference) task)
      (CWE.SynchronizationRuntime.initial cells)
) :=
@CWE.SynchronizationExamples.reference_all_no_821

theorem synchronization_reference_all_legal_steps_available : (
∀ (task : CWE.SynchronizationRuntime.Task)
  (actor : CWE.SynchronizationRuntime.Actor) (state : CWE.SynchronizationRuntime.Machine),
  CWE.SynchronizationRuntime.ReferenceInvariant task state →
    CWE.SynchronizationRuntime.Runnable task actor state →
      (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.reference task actor state).fst =
        CWE.SynchronizationRuntime.Status.advanced
) :=
@CWE.SynchronizationExamples.reference_all_legal_steps_available

theorem synchronization_reference_real_updates : (
∀ (cells : CWE.SynchronizationRuntime.Cells),
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
            CWE.SynchronizationExamples.serial (CWE.SynchronizationRuntime.initial cells)).cells.primary =
      cells.primary + 2 ∧
    (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
              CWE.SynchronizationExamples.serial (CWE.SynchronizationRuntime.initial cells)).first.phase =
        CWE.SynchronizationRuntime.Phase.ended ∧
      (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
                CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.serial
                (CWE.SynchronizationRuntime.initial cells)).second.phase =
          CWE.SynchronizationRuntime.Phase.ended ∧
        (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
                  CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.serial
                  (CWE.SynchronizationRuntime.initial cells)).first.held =
            Option.none ∧
          (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
                  CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.serial
                  (CWE.SynchronizationRuntime.initial cells)).second.held =
            Option.none
) :=
@CWE.SynchronizationExamples.reference_real_updates

theorem synchronization_missing_actual_overlap : (
CWE.ImproperSynchronization
  (CWE.SynchronizationInterpretation.protocol (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.missing)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.missing_actual_overlap

theorem synchronization_missing_without_harm_premise : (
CWE.MissingSynchronization
  (CWE.SynchronizationInterpretation.protocol (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.missing)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.missing_without_harm_premise

theorem synchronization_wrong_lock_actual_overlap : (
CWE.ImproperSynchronization
  (CWE.SynchronizationInterpretation.protocol
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.differentLocks)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.wrong_lock_actual_overlap

theorem synchronization_early_unlock_actual_overlap : (
CWE.ImproperSynchronization
  (CWE.SynchronizationInterpretation.protocol
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.earlyRelease)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.early_unlock_actual_overlap

theorem synchronization_actual_lost_updates : (
(CWE.SynchronizationRuntime.execute
          CWE.SynchronizationRuntime.Mode.missing CWE.SynchronizationExamples.sharedTask
          CWE.SynchronizationExamples.interleaved
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).cells.primary =
    1 ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.differentLocks
            CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.interleaved
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).cells.primary =
      1 ∧
    (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.earlyRelease
            CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.early
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).cells.primary =
      1
) :=
@CWE.SynchronizationExamples.actual_lost_updates

theorem synchronization_lucky_serial_trace_is_not_correct_synchronization : (
(CWE.SynchronizationRuntime.execute
          CWE.SynchronizationRuntime.Mode.differentLocks CWE.SynchronizationExamples.sharedTask
          CWE.SynchronizationExamples.serial
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).cells.primary =
    2 ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.differentLocks
            CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.serial
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).conflicts.primary =
      Bool.false ∧
    CWE.IncorrectSynchronization
      (CWE.SynchronizationInterpretation.protocol
        (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.differentLocks)
        CWE.SynchronizationExamples.sharedTask)
      (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.lucky_serial_trace_is_not_correct_synchronization

theorem synchronization_early_release_incorrect_synchronization : (
CWE.IncorrectSynchronization
  (CWE.SynchronizationInterpretation.protocol
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.earlyRelease)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.early_release_incorrect_synchronization

theorem synchronization_wrong_lock_violates_lock_contract : (
CWE.ImproperLocking
  (CWE.SynchronizationInterpretation.locking
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.differentLocks)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.wrong_lock_violates_lock_contract

theorem synchronization_early_release_violates_lock_contract : (
CWE.ImproperLocking
  (CWE.SynchronizationInterpretation.locking
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.earlyRelease)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.early_release_violates_lock_contract

theorem synchronization_ended_without_release_violates_lock_contract : (
CWE.ImproperLocking
  (CWE.SynchronizationInterpretation.locking
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.missingRelease)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.ended_without_release_violates_lock_contract

theorem synchronization_missing_release_really_blocks_other_participant : (
(CWE.SynchronizationRuntime.execute
          CWE.SynchronizationRuntime.Mode.missingRelease CWE.SynchronizationExamples.sharedTask
          [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first,
            CWE.SynchronizationRuntime.Actor.first]
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.phase =
    CWE.SynchronizationRuntime.Phase.ended ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.missingRelease
            CWE.SynchronizationExamples.sharedTask
            [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first,
              CWE.SynchronizationRuntime.Actor.first]
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.held =
      Option.some CWE.SynchronizationRuntime.Lock.primary ∧
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.missingRelease
            CWE.SynchronizationExamples.sharedTask CWE.SynchronizationRuntime.Actor.second
            (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.missingRelease
              CWE.SynchronizationExamples.sharedTask
              [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first,
                CWE.SynchronizationRuntime.Actor.first]
              (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells))).fst =
        CWE.SynchronizationRuntime.Status.blocked ∧
      (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.missingRelease
              CWE.SynchronizationExamples.sharedTask
              [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first,
                CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
              (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).cells.primary =
        1
) :=
@CWE.SynchronizationExamples.missing_release_really_blocks_other_participant

theorem synchronization_missing_release_incorrect_coordination : (
CWE.IncorrectSynchronization
  (CWE.SynchronizationInterpretation.protocol
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.missingRelease)
    CWE.SynchronizationExamples.sharedTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.missing_release_incorrect_coordination

theorem synchronization_wrong_owner_call_is_real_and_not_a_release : (
(CWE.SynchronizationRuntime.execute
          CWE.SynchronizationRuntime.Mode.wrongOwner CWE.SynchronizationExamples.disjointTask
          [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second,
            CWE.SynchronizationRuntime.Actor.first]
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.lockFailure =
    Bool.true ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.wrongOwner
            CWE.SynchronizationExamples.disjointTask
            [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second,
              CWE.SynchronizationRuntime.Actor.first]
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.held =
      Option.some CWE.SynchronizationRuntime.Lock.primary ∧
    (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.wrongOwner
              CWE.SynchronizationExamples.disjointTask
              [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second,
                CWE.SynchronizationRuntime.Actor.first]
              (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).second.held =
        Option.some CWE.SynchronizationRuntime.Lock.secondary ∧
      ¬(CWE.SynchronizationInterpretation.history
              (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.wrongOwner
                CWE.SynchronizationExamples.disjointTask
                [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second,
                  CWE.SynchronizationRuntime.Actor.first]
                (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells))).released
          CWE.SynchronizationRuntime.Lock.secondary 2
) :=
@CWE.SynchronizationExamples.wrong_owner_call_is_real_and_not_a_release

theorem synchronization_wrong_owner_lock_contract : (
CWE.ImproperLocking
  (CWE.SynchronizationInterpretation.locking
    (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.wrongOwner)
    CWE.SynchronizationExamples.disjointTask)
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.wrong_owner_lock_contract

theorem synchronization_wrong_owner_independent_of_shared_resource_overlap : (
CWE.ImproperLocking
    (CWE.SynchronizationInterpretation.locking
      (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.wrongOwner)
      CWE.SynchronizationExamples.disjointTask)
    (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells) ∧
  ¬CWE.ImproperSynchronization
        (CWE.SynchronizationInterpretation.protocol
          (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.wrongOwner)
          CWE.SynchronizationExamples.disjointTask)
        (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells) ∧
    ¬CWE.MissingSynchronization
          (CWE.SynchronizationInterpretation.protocol
            (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.wrongOwner)
            CWE.SynchronizationExamples.disjointTask)
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells) ∧
      ¬CWE.IncorrectSynchronization
          (CWE.SynchronizationInterpretation.protocol
            (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.wrongOwner)
            CWE.SynchronizationExamples.disjointTask)
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)
) :=
@CWE.SynchronizationExamples.wrong_owner_independent_of_shared_resource_overlap

theorem synchronization_blocked_acquire_is_not_successful_locking : (
(CWE.SynchronizationRuntime.step
        CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
        CWE.SynchronizationRuntime.Actor.second
        (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
          CWE.SynchronizationExamples.sharedTask [CWE.SynchronizationRuntime.Actor.first]
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells))).fst =
    CWE.SynchronizationRuntime.Status.blocked ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
            [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).second.attempted =
      Bool.true ∧
    (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
              [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
              (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).second.used =
        Bool.false ∧
      ¬(CWE.SynchronizationInterpretation.history
              (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
                CWE.SynchronizationExamples.sharedTask
                [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
                (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells))).acquired
          CWE.SynchronizationRuntime.Lock.primary 1
) :=
@CWE.SynchronizationExamples.blocked_acquire_is_not_successful_locking

theorem synchronization_critical_intervals_are_actual : (
(CWE.SynchronizationRuntime.execute
          CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
          CWE.SynchronizationExamples.serial
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.opened =
    Option.some 0 ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
            CWE.SynchronizationExamples.serial
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.closed =
      Option.some 2 ∧
    (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
              CWE.SynchronizationExamples.serial
              (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).second.opened =
        Option.some 3 ∧
      (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
                CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.serial
                (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).second.closed =
          Option.some 5 ∧
        (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.missing
                  CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.interleaved
                  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.opened =
            Option.some 0 ∧
          (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.missing
                    CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.interleaved
                    (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).second.opened =
              Option.some 1 ∧
            (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.missing
                    CWE.SynchronizationExamples.sharedTask CWE.SynchronizationExamples.interleaved
                    (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).conflicts.primary =
              Bool.true
) :=
@CWE.SynchronizationExamples.critical_intervals_are_actual

theorem synchronization_different_resources_can_be_active_together : (
(CWE.SynchronizationRuntime.execute
          CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.disjointTask
          [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.active =
    Option.some CWE.SynchronizationRuntime.Resource.primary ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.disjointTask
            [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).second.active =
      Option.some CWE.SynchronizationRuntime.Resource.secondary ∧
    (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
            CWE.SynchronizationExamples.disjointTask CWE.SynchronizationExamples.interleaved
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).cells =
        { primary := 1, secondary := 1 } ∧
      (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
            CWE.SynchronizationExamples.disjointTask CWE.SynchronizationExamples.interleaved
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).conflicts =
        { primary := Bool.false, secondary := Bool.false }
) :=
@CWE.SynchronizationExamples.different_resources_can_be_active_together

theorem synchronization_nonexclusive_sharing_not_reported : (
∀
  (operation : CWE.SynchronizationInterpretation.StepOperation) (cells : CWE.SynchronizationRuntime.Cells),
  ¬CWE.ImproperSynchronization
        (CWE.SynchronizationInterpretation.protocol operation CWE.SynchronizationExamples.ordinaryTask)
        (CWE.SynchronizationRuntime.initial cells) ∧
    ¬CWE.MissingSynchronization
          (CWE.SynchronizationInterpretation.protocol operation CWE.SynchronizationExamples.ordinaryTask)
          (CWE.SynchronizationRuntime.initial cells) ∧
      ¬CWE.IncorrectSynchronization
          (CWE.SynchronizationInterpretation.protocol operation CWE.SynchronizationExamples.ordinaryTask)
          (CWE.SynchronizationRuntime.initial cells)
) :=
@CWE.SynchronizationExamples.nonexclusive_sharing_not_reported

theorem synchronization_one_participant_not_concurrent : (
∀
  (operation : CWE.SynchronizationInterpretation.StepOperation) (cells : CWE.SynchronizationRuntime.Cells),
  ¬CWE.ImproperSynchronization
        (CWE.SynchronizationInterpretation.protocol operation CWE.SynchronizationExamples.oneParticipant)
        (CWE.SynchronizationRuntime.initial cells) ∧
    ¬CWE.MissingSynchronization
          (CWE.SynchronizationInterpretation.protocol operation CWE.SynchronizationExamples.oneParticipant)
          (CWE.SynchronizationRuntime.initial cells) ∧
      ¬CWE.IncorrectSynchronization
          (CWE.SynchronizationInterpretation.protocol operation CWE.SynchronizationExamples.oneParticipant)
          (CWE.SynchronizationRuntime.initial cells)
) :=
@CWE.SynchronizationExamples.one_participant_not_concurrent

theorem synchronization_atomic_all_safe : (
∀ (task : CWE.SynchronizationRuntime.Task)
  (cells : CWE.SynchronizationRuntime.Cells),
  ¬CWE.ImproperSynchronization
        (CWE.SynchronizationInterpretation.protocol
          (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.atomic) task)
        (CWE.SynchronizationRuntime.initial cells) ∧
    ¬CWE.ImproperLocking
          (CWE.SynchronizationInterpretation.locking
            (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.atomic) task)
          (CWE.SynchronizationRuntime.initial cells) ∧
      ¬CWE.MissingSynchronization
            (CWE.SynchronizationInterpretation.protocol
              (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.atomic) task)
            (CWE.SynchronizationRuntime.initial cells) ∧
        ¬CWE.IncorrectSynchronization
            (CWE.SynchronizationInterpretation.protocol
              (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.atomic) task)
            (CWE.SynchronizationRuntime.initial cells)
) :=
@CWE.SynchronizationExamples.atomic_all_safe

theorem synchronization_atomic_single_step_effects : (
(CWE.SynchronizationRuntime.execute
          CWE.SynchronizationRuntime.Mode.atomic CWE.SynchronizationExamples.sharedTask
          [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).cells.primary =
    2 ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.atomic CWE.SynchronizationExamples.sharedTask
            [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.phase =
      CWE.SynchronizationRuntime.Phase.ended ∧
    (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.atomic CWE.SynchronizationExamples.sharedTask
              [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
              (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).second.phase =
        CWE.SynchronizationRuntime.Phase.ended ∧
      (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.atomic CWE.SynchronizationExamples.sharedTask
              [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second]
              (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.held =
        Option.none
) :=
@CWE.SynchronizationExamples.atomic_single_step_effects

theorem synchronization_empty_schedule_does_not_complete_participants : (
CWE.SynchronizationRuntime.perform
      CWE.SynchronizationRuntime.Mode.reference (Option.some CWE.SynchronizationExamples.request) [] [] =
    {
      outcome :=
        CWE.SynchronizationRuntime.Outcome.executed
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells),
      audit := [] } ∧
  (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells).first.phase =
      CWE.SynchronizationRuntime.Phase.start ∧
    (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells).second.used = Bool.false
) :=
@CWE.SynchronizationExamples.empty_schedule_does_not_complete_participants

theorem synchronization_unknown_request_is_audited : (
∀ (mode : CWE.SynchronizationRuntime.Mode)
  (schedule : List Nat) (history : List CWE.SynchronizationRuntime.Audit),
  CWE.SynchronizationRuntime.perform mode Option.none schedule history =
    { outcome := CWE.SynchronizationRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unknownRequest Option.none,
      audit :=
        history ++
          [{ occurrence := Option.none, tick := Option.none, actor := Option.none,
              status := CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.unknownRequest }] }
) :=
@CWE.SynchronizationExamples.unknown_request_is_audited

theorem synchronization_all_runtime_history_preserved : (
∀ (mode : CWE.SynchronizationRuntime.Mode)
  (available : Option CWE.SynchronizationRuntime.Request) (schedule : List Nat)
  (history : List CWE.SynchronizationRuntime.Audit),
  ∃ suffix, (CWE.SynchronizationRuntime.perform mode available schedule history).audit = history ++ suffix
) :=
@CWE.SynchronizationExamples.all_runtime_history_preserved

theorem synchronization_unsupported_actor_is_audited : (
∀ (mode : CWE.SynchronizationRuntime.Mode)
  (history : List CWE.SynchronizationRuntime.Audit),
  CWE.SynchronizationRuntime.perform mode (Option.some CWE.SynchronizationExamples.request) [2] history =
    {
      outcome :=
        CWE.SynchronizationRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unsupportedActor
          (Option.some (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)),
      audit :=
        history ++
          [{ occurrence := Option.some 50, tick := Option.some 0, actor := Option.none,
              status := CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.unsupportedActor }] }
) :=
@CWE.SynchronizationExamples.unsupported_actor_is_audited

theorem synchronization_unsupported_primitive_is_audited : (
∀ (history : List CWE.SynchronizationRuntime.Audit),
  (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.unsupported
          (Option.some CWE.SynchronizationExamples.request) [0] history).outcome =
      CWE.SynchronizationRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.unsupportedPrimitive
        (Option.some
          (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.unsupported
              CWE.SynchronizationExamples.sharedTask CWE.SynchronizationRuntime.Actor.first
              (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).snd) ∧
    (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.unsupported
          (Option.some CWE.SynchronizationExamples.request) [0] history).audit =
      history ++
        [{ occurrence := Option.some 50, tick := Option.some 0,
            actor := Option.some CWE.SynchronizationRuntime.Actor.first,
            status := CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.unsupportedPrimitive }]
) :=
@CWE.SynchronizationExamples.unsupported_primitive_is_audited

theorem synchronization_wrong_owner_error_and_state_retained : (
∀ (history : List CWE.SynchronizationRuntime.Audit),
  (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.wrongOwner
        (Option.some CWE.SynchronizationExamples.wrongOwnerRequest) [0, 1, 0] history).outcome =
    CWE.SynchronizationRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.wrongOwner
      (Option.some
        (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.wrongOwner
          CWE.SynchronizationExamples.disjointTask
          [CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.second,
            CWE.SynchronizationRuntime.Actor.first]
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)))
) :=
@CWE.SynchronizationExamples.wrong_owner_error_and_state_retained

theorem synchronization_every_halted_step_preserves_actual_state : (
∀ (mode : CWE.SynchronizationRuntime.Mode)
  (task : CWE.SynchronizationRuntime.Task) (actor : CWE.SynchronizationRuntime.Actor)
  (state : CWE.SynchronizationRuntime.Machine) (reason : CWE.SynchronizationRuntime.Failure),
  state.failure = Option.some reason →
    CWE.SynchronizationRuntime.step mode task actor state = (CWE.SynchronizationRuntime.Status.error reason, state)
) :=
@CWE.SynchronizationExamples.every_halted_step_preserves_actual_state

theorem synchronization_first_error_prevents_later_scheduled_access : (
(CWE.SynchronizationRuntime.execute
          CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.oneParticipant
          [CWE.SynchronizationRuntime.Actor.second, CWE.SynchronizationRuntime.Actor.first,
            CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first]
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).first.used =
    Bool.false ∧
  (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
          CWE.SynchronizationExamples.oneParticipant
          [CWE.SynchronizationRuntime.Actor.second, CWE.SynchronizationRuntime.Actor.first,
            CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first]
          (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).cells =
      CWE.SynchronizationExamples.zeroCells ∧
    (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
            CWE.SynchronizationExamples.oneParticipant
            [CWE.SynchronizationRuntime.Actor.second, CWE.SynchronizationRuntime.Actor.first,
              CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first]
            (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).clock =
        1 ∧
      (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
                CWE.SynchronizationExamples.oneParticipant
                [CWE.SynchronizationRuntime.Actor.second, CWE.SynchronizationRuntime.Actor.first,
                  CWE.SynchronizationRuntime.Actor.first, CWE.SynchronizationRuntime.Actor.first]
                (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)).trace.length =
          1 ∧
        (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.reference
              (Option.some
                (let __src := CWE.SynchronizationExamples.request;
                { occurrence := __src.occurrence, task := CWE.SynchronizationExamples.oneParticipant,
                  cells := __src.cells }))
              [1, 0, 0, 0] []).outcome =
          CWE.SynchronizationRuntime.Outcome.error CWE.SynchronizationRuntime.Failure.inactiveParticipant
            (Option.some
              (CWE.SynchronizationRuntime.execute CWE.SynchronizationRuntime.Mode.reference
                CWE.SynchronizationExamples.oneParticipant [CWE.SynchronizationRuntime.Actor.second]
                (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells)))
) :=
@CWE.SynchronizationExamples.first_error_prevents_later_scheduled_access

theorem synchronization_unsupported_program_phase_is_an_error : (
(CWE.SynchronizationRuntime.step
        CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.sharedTask
        CWE.SynchronizationRuntime.Actor.first
        (let __src := CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells;
        {
          first :=
            let __src := CWE.SynchronizationRuntime.fresh;
            { phase := CWE.SynchronizationRuntime.Phase.releasedEarly, active := __src.active, held := __src.held,
              snapshot := __src.snapshot, used := __src.used, attempted := __src.attempted,
              lockFailure := __src.lockFailure, opened := __src.opened, closed := __src.closed },
          second := __src.second, cells := __src.cells, conflicts := __src.conflicts, clock := __src.clock,
          trace := __src.trace, failure := __src.failure })).fst =
    CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.unsupportedPrimitive ∧
  (CWE.SynchronizationRuntime.step CWE.SynchronizationRuntime.Mode.atomic CWE.SynchronizationExamples.sharedTask
        CWE.SynchronizationRuntime.Actor.first
        (let __src := CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells;
        {
          first :=
            let __src := CWE.SynchronizationRuntime.fresh;
            { phase := CWE.SynchronizationRuntime.Phase.inside, active := __src.active, held := __src.held,
              snapshot := __src.snapshot, used := __src.used, attempted := __src.attempted,
              lockFailure := __src.lockFailure, opened := __src.opened, closed := __src.closed },
          second := __src.second, cells := __src.cells, conflicts := __src.conflicts, clock := __src.clock,
          trace := __src.trace, failure := __src.failure })).fst =
    CWE.SynchronizationRuntime.Status.error CWE.SynchronizationRuntime.Failure.unsupportedPrimitive
) :=
@CWE.SynchronizationExamples.unsupported_program_phase_is_an_error

theorem synchronization_every_analysis_error_is_retained : (
∀ (occurrence : Nat) (reason : CWE.SynchronizationRuntime.ObservationFailure) (history : List (Nat × CWE.SynchronizationRuntime.ObservationAudit)), (CWE.SynchronizationRuntime.audited (α := Unit) occurrence (.error reason) history).2 = history ++ [(occurrence, .error reason)]
) :=
@CWE.SynchronizationExamples.every_analysis_error_is_retained

theorem synchronization_unknown_inputs_are_distinct : (
CWE.SynchronizationRuntime.interpretRequest Option.none =
    Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownRequest ∧
  CWE.SynchronizationRuntime.interpretRequest
        (Option.some
          { occurrence := 50, task := Option.none, cells := Option.some CWE.SynchronizationExamples.zeroCells }) =
      Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownTask ∧
    CWE.SynchronizationRuntime.interpretRequest
          (Option.some
            { occurrence := 50, task := Option.some CWE.SynchronizationExamples.sharedTask, cells := Option.none }) =
        Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownCells ∧
      CWE.SynchronizationRuntime.interpretRequest
          (Option.some
            { occurrence := 50, task := Option.some CWE.SynchronizationExamples.sharedTask,
              cells := Option.some CWE.SynchronizationExamples.zeroCells }) =
        Except.ok CWE.SynchronizationExamples.request
) :=
@CWE.SynchronizationExamples.unknown_inputs_are_distinct

theorem synchronization_observed_request_occurrence_bound : (
∀
  (history : List (Nat × CWE.SynchronizationRuntime.ObservationAudit)),
  CWE.SynchronizationRuntime.observeRequest 50
        (Option.some
          { occurrence := 51, task := Option.some CWE.SynchronizationExamples.sharedTask,
            cells := Option.some CWE.SynchronizationExamples.zeroCells })
        history =
      (Except.error CWE.SynchronizationRuntime.ObservationFailure.requestMismatch,
        history ++
          [(50,
              CWE.SynchronizationRuntime.ObservationAudit.error
                CWE.SynchronizationRuntime.ObservationFailure.requestMismatch)]) ∧
    CWE.SynchronizationRuntime.observeRequest 50
        (Option.some
          { occurrence := 50, task := Option.some CWE.SynchronizationExamples.sharedTask,
            cells := Option.some CWE.SynchronizationExamples.zeroCells })
        history =
      (Except.ok CWE.SynchronizationExamples.request,
        history ++ [(50, CWE.SynchronizationRuntime.ObservationAudit.observed)])
) :=
@CWE.SynchronizationExamples.observed_request_occurrence_bound

theorem synchronization_unknown_execution_is_not_safe_empty_run : (
∀
  (history : List (Nat × CWE.SynchronizationRuntime.ObservationAudit)),
  CWE.SynchronizationRuntime.observeExecution CWE.SynchronizationRuntime.Mode.reference
        CWE.SynchronizationExamples.request CWE.SynchronizationExamples.rawSerial [] Option.none history =
      (Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownOutput,
        history ++
          [(50,
              CWE.SynchronizationRuntime.ObservationAudit.error
                CWE.SynchronizationRuntime.ObservationFailure.unknownOutput)]) ∧
    CWE.SynchronizationRuntime.observeExecution CWE.SynchronizationRuntime.Mode.reference
        CWE.SynchronizationExamples.request CWE.SynchronizationExamples.rawSerial []
        (Option.some
          { request := CWE.SynchronizationExamples.request, schedule := CWE.SynchronizationExamples.rawSerial,
            output := Option.none })
        history =
      (Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownState,
        history ++
          [(50,
              CWE.SynchronizationRuntime.ObservationAudit.error
                CWE.SynchronizationRuntime.ObservationFailure.unknownState)])
) :=
@CWE.SynchronizationExamples.unknown_execution_is_not_safe_empty_run

theorem synchronization_actual_closed_execution_observation_accepted : (
CWE.SynchronizationRuntime.interpretExecution
    CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.request CWE.SynchronizationExamples.rawSerial
    []
    (Option.some
      { request := CWE.SynchronizationExamples.request, schedule := CWE.SynchronizationExamples.rawSerial,
        output :=
          Option.some
            (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.reference
              (Option.some CWE.SynchronizationExamples.request) CWE.SynchronizationExamples.rawSerial []) }) =
  Except.ok
    (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.reference
      (Option.some CWE.SynchronizationExamples.request) CWE.SynchronizationExamples.rawSerial [])
) :=
@CWE.SynchronizationExamples.actual_closed_execution_observation_accepted

theorem synchronization_foreign_context_and_schedule_refused : (
CWE.SynchronizationRuntime.interpretExecution
      CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.request
      CWE.SynchronizationExamples.rawSerial []
      (Option.some
        {
          request :=
            let __src := CWE.SynchronizationExamples.request;
            { occurrence := 51, task := __src.task, cells := __src.cells },
          schedule := CWE.SynchronizationExamples.rawSerial,
          output :=
            Option.some
              (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.reference
                (Option.some CWE.SynchronizationExamples.request) CWE.SynchronizationExamples.rawSerial []) }) =
    Except.error CWE.SynchronizationRuntime.ObservationFailure.requestMismatch ∧
  CWE.SynchronizationRuntime.interpretExecution CWE.SynchronizationRuntime.Mode.reference
      CWE.SynchronizationExamples.request CWE.SynchronizationExamples.rawSerial []
      (Option.some
        { request := CWE.SynchronizationExamples.request, schedule := [],
          output :=
            Option.some
              (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.reference
                (Option.some CWE.SynchronizationExamples.request) CWE.SynchronizationExamples.rawSerial []) }) =
    Except.error CWE.SynchronizationRuntime.ObservationFailure.requestMismatch
) :=
@CWE.SynchronizationExamples.foreign_context_and_schedule_refused

theorem synchronization_invented_effects_and_lock_labels_refused : (
CWE.SynchronizationRuntime.interpretExecution
      CWE.SynchronizationRuntime.Mode.reference CWE.SynchronizationExamples.request
      CWE.SynchronizationExamples.rawSerial []
      (Option.some
        { request := CWE.SynchronizationExamples.request, schedule := CWE.SynchronizationExamples.rawSerial,
          output :=
            Option.some
              {
                outcome :=
                  CWE.SynchronizationRuntime.Outcome.executed
                    (CWE.SynchronizationRuntime.initial CWE.SynchronizationExamples.zeroCells),
                audit := [] } }) =
    Except.error CWE.SynchronizationRuntime.ObservationFailure.executionMismatch ∧
  CWE.SynchronizationRuntime.interpretExecution CWE.SynchronizationRuntime.Mode.reference
      CWE.SynchronizationExamples.request CWE.SynchronizationExamples.rawSerial []
      (Option.some
        { request := CWE.SynchronizationExamples.request, schedule := CWE.SynchronizationExamples.rawSerial,
          output :=
            Option.some
              (CWE.SynchronizationRuntime.perform CWE.SynchronizationRuntime.Mode.differentLocks
                (Option.some CWE.SynchronizationExamples.request) CWE.SynchronizationExamples.rawSerial []) }) =
    Except.error CWE.SynchronizationRuntime.ObservationFailure.executionMismatch
) :=
@CWE.SynchronizationExamples.invented_effects_and_lock_labels_refused

end VulnologyTests.Proofs.SynchronizationExamples
