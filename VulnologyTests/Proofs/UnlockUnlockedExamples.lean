import VulnologyExamples.UnlockUnlockedExamples

namespace VulnologyTests.Proofs.UnlockUnlockedExamples

theorem unlock_unlocked_double_release_is_832 : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (cells occurrence), UnlockOfUnlockedResource (interpretation step .doubleRelease (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence))
) :=
CWE.UnlockUnlockedExamples.double_release_is_832

theorem unlock_unlocked_rejected_unlock_is_still_a_real_attempt : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in (step .doubleRelease request .first (beforeDuplicate request)).1 = .error .wrongResource ∧
    ((afterDuplicate request).trace.getLast?.map Record.invoked) = some true ∧
    ((afterDuplicate request).trace.getLast?.map Record.command) = some (some (.release .primary)) ∧
    ((afterDuplicate request).trace.getLast?.bind (fun record => record.execution.released)) = none ∧
    (afterDuplicate request).first.releases.primary = 2 ∧
    knownUnlocked (beforeDuplicate request) .primary
) :=
CWE.UnlockUnlockedExamples.rejected_unlock_is_still_a_real_attempt

theorem unlock_unlocked_one_attempt_is_sufficient : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in UnlockOfUnlockedResource (interpretation step .doubleRelease request) singleStart
) :=
CWE.UnlockUnlockedExamples.one_attempt_is_sufficient

theorem unlock_unlocked_identical_error_does_not_prove_unlocked : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in (step .doubleRelease request .first singleStart).1 = .error .wrongResource ∧
    (step .doubleRelease request .first otherHolds).1 = .error .wrongResource ∧
    knownUnlocked singleStart .primary ∧ ¬ knownUnlocked otherHolds .primary ∧
    attemptedUnlock .doubleRelease request otherHolds .first
      (step .doubleRelease request .first otherHolds).2 .primary .first ∧
    (step .doubleRelease request .first wrongOwnerFree).1 = .error .wrongOwner ∧
    (step .doubleRelease request .first wrongOwnerHeld).1 = .error .wrongOwner ∧
    knownUnlocked wrongOwnerFree .primary ∧ ¬ knownUnlocked wrongOwnerHeld .primary
) :=
CWE.UnlockUnlockedExamples.identical_error_does_not_prove_unlocked

theorem unlock_unlocked_no_critical_label_or_excess_budget_is_required : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in UnlockOfUnlockedResource (interpretation step .doubleRelease noncritical) noncriticalStart ∧
    noncritical.task.primaryCritical = false ∧
    (step .doubleRelease noncritical .first noncriticalStart).2.first.releases.primary = 1 ∧
    ¬ (noncritical.allowance.release .primary .first <
      (step .doubleRelease noncritical .first noncriticalStart).2.first.releases.primary)
) :=
CWE.UnlockUnlockedExamples.no_critical_label_or_excess_budget_is_required

theorem unlock_unlocked_empty_schedule_has_no_unlock_call : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in (runSchedule .doubleRelease request [] (initial request) []).outcome = .executed (initial request) ∧
    (initial request).trace = [] ∧ (initial request).first.releases.primary = 0
) :=
CWE.UnlockUnlockedExamples.empty_schedule_has_no_unlock_call

theorem unlock_unlocked_disabled_syntactic_release_is_not_invoked : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in nextCommand .doubleRelease .first singleStart = some (.release .primary) ∧
    ((step .doubleRelease disabled .first singleStart).2.trace.getLast?.map Record.invoked) = some false ∧
    ((step .doubleRelease disabled .first singleStart).2.trace.getLast?.bind
      (fun record => record.execution.operation)) = none ∧
    (step .doubleRelease disabled .first singleStart).1 = .error .inactiveParticipant
) :=
CWE.UnlockUnlockedExamples.disabled_syntactic_release_is_not_invoked

theorem unlock_unlocked_pending_mismatch_does_not_invoke_release : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ((step .doubleRelease request .first mismatch).2.trace.getLast?.map Record.invoked) = some false ∧
    ((step .doubleRelease request .first mismatch).2.trace.getLast?.bind
      (fun record => record.execution.operation)) = none ∧
    (step .doubleRelease request .first mismatch).1 = .error .wrongResource
) :=
CWE.UnlockUnlockedExamples.pending_mismatch_does_not_invoke_release

theorem unlock_unlocked_halted_continuation_cannot_reattribute_old_attempt : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (actor schedule history), step .doubleRelease request actor (afterDuplicate request) =
      (.error .wrongResource,afterDuplicate request) ∧
    runSchedule .doubleRelease request schedule (afterDuplicate request) history =
      ⟨.error .wrongResource (some (afterDuplicate request)),history⟩
) :=
CWE.UnlockUnlockedExamples.halted_continuation_cannot_reattribute_old_attempt

theorem unlock_unlocked_legitimate_two_rounds_do_not_unlock_unlocked_at_either_call : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in let firstBefore := execute .twoRounds request [.first] (initial request)
    let secondBefore := execute .twoRounds request [.first,.first,.first] (initial request)
    ¬ knownUnlocked firstBefore .primary ∧ ¬ knownUnlocked secondBefore .primary ∧
    (runSchedule .twoRounds request [0,0,0,0] (initial request) []).outcome =
      .executed (execute .twoRounds request [.first,.first,.first,.first] (initial request))
) :=
CWE.UnlockUnlockedExamples.legitimate_two_rounds_do_not_unlock_unlocked_at_either_call

theorem unlock_unlocked_unknown_resource_is_logged : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership request singleStart .primary (some ⟨none,some none,some none⟩) history =
      (.error .unknownResource,history ++ [(832,.error .unknownResource)])
) :=
CWE.UnlockUnlockedExamples.unknown_resource_is_logged

theorem unlock_unlocked_missing_first_owner_is_logged : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership request singleStart .primary (some ⟨some .primary,none,some none⟩) history =
      (.error .unknownFirstOwner,history ++ [(832,.error .unknownFirstOwner)])
) :=
CWE.UnlockUnlockedExamples.missing_first_owner_is_logged

theorem unlock_unlocked_missing_second_owner_is_logged : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership request singleStart .primary (some ⟨some .primary,some none,none⟩) history =
      (.error .unknownSecondOwner,history ++ [(832,.error .unknownSecondOwner)])
) :=
CWE.UnlockUnlockedExamples.missing_second_owner_is_logged

theorem unlock_unlocked_absent_observation_is_logged : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership request singleStart .primary none history =
      (.error .unknownObservation,history ++ [(832,.error .unknownObservation)])
) :=
CWE.UnlockUnlockedExamples.absent_observation_is_logged

theorem unlock_unlocked_forged_unlocked_owner_is_rejected : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership request otherHolds .primary (some ⟨some .primary,some none,some none⟩) history =
      (.error .ownershipMismatch,history ++ [(832,.error .ownershipMismatch)])
) :=
CWE.UnlockUnlockedExamples.forged_unlocked_owner_is_rejected

theorem unlock_unlocked_known_other_owner_is_a_locked_observation : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership request otherHolds .primary (some (observedOwnership otherHolds .primary)) history =
      (.ok false,history ++ [(832,.ok ())])
) :=
CWE.UnlockUnlockedExamples.known_other_owner_is_a_locked_observation

theorem unlock_unlocked_known_both_free_is_a_positive_unlocked_observation : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership request singleStart .primary (some (observedOwnership singleStart .primary)) history =
      (.ok true,history ++ [(832,.ok ())])
) :=
CWE.UnlockUnlockedExamples.known_both_free_is_a_positive_unlocked_observation

theorem unlock_unlocked_pool_state_is_not_binary_unlocked_evidence : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership poolRequest singleStart .primary (some (observedOwnership singleStart .primary)) history =
      (.error .notBinaryMutex,history ++ [(832,.error .notBinaryMutex)])
) :=
CWE.UnlockUnlockedExamples.pool_state_is_not_binary_unlocked_evidence

theorem unlock_unlocked_foreign_resource_is_logged : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ∀ (history), observeOwnership request singleStart .primary (some ⟨some .secondary,some none,some none⟩) history =
      (.error .resourceMismatch,history ++ [(832,.error .resourceMismatch)])
) :=
CWE.UnlockUnlockedExamples.foreign_resource_is_logged

theorem unlock_unlocked_ordered_all_schedules_safe : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked in ∀ cells occurrence, ¬ UnlockOfUnlockedResource (interpretation step .ordered (orderedRequest cells occurrence)) (initial (orderedRequest cells occurrence))
) :=
CWE.UnlockUnlocked.ordered_all_schedules_safe

end VulnologyTests.Proofs.UnlockUnlockedExamples
