import Vulnology.CWE.UnlockUnlockedInterpretation

/-! Actual unlock attempts and the boundaries that make 832 independent from
excess call accounting and ownership errors. No axiom supplies an observation. -/
namespace CWE.UnlockUnlockedExamples

open LockProgressRuntime UnlockUnlocked

abbrev request : Request := orderedRequest ⟨0,0⟩ 832
def beforeDuplicate (request : Request) : Machine :=
  execute .doubleRelease request [.first,.first] (initial request)
def afterDuplicate (request : Request) : Machine :=
  (step .doubleRelease request .first (beforeDuplicate request)).2

theorem double_release_is_832 (cells occurrence) :
    UnlockOfUnlockedResource (interpretation step .doubleRelease (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := by
  let request := orderedRequest cells occurrence
  refine ⟨[.first,.first],beforeDuplicate request,.first,afterDuplicate request,.primary,.first,
    execute_runs _ _ _ _,rfl,?_,?_⟩
  · refine ⟨rfl,rfl,rfl,rfl,(afterDuplicate request).trace[2]'(by change 2 < 3; decide),rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨by change (none : Option SynchronizationRuntime.Lock) ≠ some .primary; decide,
      by change (none : Option SynchronizationRuntime.Lock) ≠ some .primary; decide⟩

theorem rejected_unlock_is_still_a_real_attempt :
    (step .doubleRelease request .first (beforeDuplicate request)).1 = .error .wrongResource ∧
    ((afterDuplicate request).trace.getLast?.map Record.invoked) = some true ∧
    ((afterDuplicate request).trace.getLast?.map Record.command) = some (some (.release .primary)) ∧
    ((afterDuplicate request).trace.getLast?.bind (fun record => record.execution.released)) = none ∧
    (afterDuplicate request).first.releases.primary = 2 ∧
    knownUnlocked (beforeDuplicate request) .primary := by decide

/-- One actual call, without any prior lock or earlier release in this caller. -/
def singleStart : Machine := { initial request with first := { fresh with cursor := 1 } }
def singleAfter : Machine := (step .doubleRelease request .first singleStart).2

theorem one_attempt_is_sufficient :
    UnlockOfUnlockedResource (interpretation step .doubleRelease request) singleStart := by
  refine ⟨[],singleStart,.first,singleAfter,.primary,.first,.nil _,rfl,?_,?_⟩
  · exact ⟨rfl,rfl,rfl,rfl,singleAfter.trace[0],rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨by decide,by decide⟩

def otherHolds : Machine :=
  { singleStart with primaryMutex :=
    { singleStart.primaryMutex with second :=
      { singleStart.primaryMutex.second with active := some .primary, held := some .primary } } }

def wrongOwnerFree : Machine := { singleStart with primaryMutex :=
  { singleStart.primaryMutex with first := { singleStart.primaryMutex.first with active := some .primary } } }
def wrongOwnerHeld : Machine := { otherHolds with primaryMutex :=
  { otherHolds.primaryMutex with first := { otherHolds.primaryMutex.first with active := some .primary } } }

theorem identical_error_does_not_prove_unlocked :
    (step .doubleRelease request .first singleStart).1 = .error .wrongResource ∧
    (step .doubleRelease request .first otherHolds).1 = .error .wrongResource ∧
    knownUnlocked singleStart .primary ∧ ¬ knownUnlocked otherHolds .primary ∧
    attemptedUnlock .doubleRelease request otherHolds .first
      (step .doubleRelease request .first otherHolds).2 .primary .first ∧
    (step .doubleRelease request .first wrongOwnerFree).1 = .error .wrongOwner ∧
    (step .doubleRelease request .first wrongOwnerHeld).1 = .error .wrongOwner ∧
    knownUnlocked wrongOwnerFree .primary ∧ ¬ knownUnlocked wrongOwnerHeld .primary := by
  refine ⟨rfl,rfl,⟨by decide,by decide⟩,by decide,?_,rfl,rfl,⟨by decide,by decide⟩,by decide⟩
  exact ⟨rfl,rfl,rfl,rfl,(step .doubleRelease request .first otherHolds).2.trace[0],
    rfl,rfl,rfl,rfl,rfl⟩

def noncritical : Request := { request with task :=
  { request.task with primaryCritical := false, secondaryCritical := false }, allowance :=
  ⟨⟨100,100⟩,⟨100,100⟩,⟨100,100⟩,⟨100,100⟩⟩ }
def noncriticalStart : Machine := { initial noncritical with first := { fresh with cursor := 1 } }

theorem no_critical_label_or_excess_budget_is_required :
    UnlockOfUnlockedResource (interpretation step .doubleRelease noncritical) noncriticalStart ∧
    noncritical.task.primaryCritical = false ∧
    (step .doubleRelease noncritical .first noncriticalStart).2.first.releases.primary = 1 ∧
    ¬ (noncritical.allowance.release .primary .first <
      (step .doubleRelease noncritical .first noncriticalStart).2.first.releases.primary) := by
  refine ⟨?_,rfl,rfl,by decide⟩
  refine ⟨[],noncriticalStart,.first,(step .doubleRelease noncritical .first noncriticalStart).2,
    .primary,.first,.nil _,rfl,?_,⟨by decide,by decide⟩⟩
  exact ⟨rfl,rfl,rfl,rfl,(step .doubleRelease noncritical .first noncriticalStart).2.trace[0],
    rfl,rfl,rfl,rfl,rfl⟩

theorem empty_schedule_has_no_unlock_call :
    (runSchedule .doubleRelease request [] (initial request) []).outcome = .executed (initial request) ∧
    (initial request).trace = [] ∧ (initial request).first.releases.primary = 0 := ⟨rfl,rfl,rfl⟩

def disabled : Request := { request with task := { request.task with firstEnabled := false } }

theorem disabled_syntactic_release_is_not_invoked :
    nextCommand .doubleRelease .first singleStart = some (.release .primary) ∧
    ((step .doubleRelease disabled .first singleStart).2.trace.getLast?.map Record.invoked) = some false ∧
    ((step .doubleRelease disabled .first singleStart).2.trace.getLast?.bind
      (fun record => record.execution.operation)) = none ∧
    (step .doubleRelease disabled .first singleStart).1 = .error .inactiveParticipant := by decide

def mismatch : Machine := { singleStart with first := { singleStart.first with waiting := some .primary } }

theorem pending_mismatch_does_not_invoke_release :
    ((step .doubleRelease request .first mismatch).2.trace.getLast?.map Record.invoked) = some false ∧
    ((step .doubleRelease request .first mismatch).2.trace.getLast?.bind
      (fun record => record.execution.operation)) = none ∧
    (step .doubleRelease request .first mismatch).1 = .error .wrongResource := by decide

theorem halted_continuation_cannot_reattribute_old_attempt (actor schedule history) :
    step .doubleRelease request actor (afterDuplicate request) =
      (.error .wrongResource,afterDuplicate request) ∧
    runSchedule .doubleRelease request schedule (afterDuplicate request) history =
      ⟨.error .wrongResource (some (afterDuplicate request)),history⟩ :=
  ⟨halted_step_has_no_effect _ _ _ _ _ rfl,halted_schedule_has_no_effect _ _ _ _ _ _ rfl⟩

theorem legitimate_two_rounds_do_not_unlock_unlocked_at_either_call :
    let firstBefore := execute .twoRounds request [.first] (initial request)
    let secondBefore := execute .twoRounds request [.first,.first,.first] (initial request)
    ¬ knownUnlocked firstBefore .primary ∧ ¬ knownUnlocked secondBefore .primary ∧
    (runSchedule .twoRounds request [0,0,0,0] (initial request) []).outcome =
      .executed (execute .twoRounds request [.first,.first,.first,.first] (initial request)) := by decide

theorem unknown_resource_is_logged (history) :
    observeOwnership request singleStart .primary (some ⟨none,some none,some none⟩) history =
      (.error .unknownResource,history ++ [(832,.error .unknownResource)]) := rfl

theorem missing_first_owner_is_logged (history) :
    observeOwnership request singleStart .primary (some ⟨some .primary,none,some none⟩) history =
      (.error .unknownFirstOwner,history ++ [(832,.error .unknownFirstOwner)]) := rfl

theorem missing_second_owner_is_logged (history) :
    observeOwnership request singleStart .primary (some ⟨some .primary,some none,none⟩) history =
      (.error .unknownSecondOwner,history ++ [(832,.error .unknownSecondOwner)]) := rfl

theorem absent_observation_is_logged (history) :
    observeOwnership request singleStart .primary none history =
      (.error .unknownObservation,history ++ [(832,.error .unknownObservation)]) := rfl

theorem forged_unlocked_owner_is_rejected (history) :
    observeOwnership request otherHolds .primary (some ⟨some .primary,some none,some none⟩) history =
      (.error .ownershipMismatch,history ++ [(832,.error .ownershipMismatch)]) := rfl

theorem known_other_owner_is_a_locked_observation (history) :
    observeOwnership request otherHolds .primary (some (observedOwnership otherHolds .primary)) history =
      (.ok false,history ++ [(832,.ok ())]) := rfl

theorem known_both_free_is_a_positive_unlocked_observation (history) :
    observeOwnership request singleStart .primary (some (observedOwnership singleStart .primary)) history =
      (.ok true,history ++ [(832,.ok ())]) := rfl

def poolRequest : Request := { request with task := { request.task with primaryMechanism := .countingPool } }

theorem pool_state_is_not_binary_unlocked_evidence (history) :
    observeOwnership poolRequest singleStart .primary (some (observedOwnership singleStart .primary)) history =
      (.error .notBinaryMutex,history ++ [(832,.error .notBinaryMutex)]) := rfl

theorem foreign_resource_is_logged (history) :
    observeOwnership request singleStart .primary (some ⟨some .secondary,some none,some none⟩) history =
      (.error .resourceMismatch,history ++ [(832,.error .resourceMismatch)]) := rfl

end CWE.UnlockUnlockedExamples
