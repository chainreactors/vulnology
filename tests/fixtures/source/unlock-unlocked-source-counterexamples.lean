namespace SourceUnlockUnlockedCounterexamples
open CWE CWE.LockProgressRuntime SourceUnlockUnlocked SourceUnlockUnlockedExamples
def returnedState (output : CWE.LockProgressRuntime.Output) : Option Machine :=
  match output.outcome with
  | .executed state => some state
  | .error _ retained => retained

def outcomeKind (output : CWE.LockProgressRuntime.Output) : Bool :=
  match output.outcome with | .executed _ => true | .error _ _ => false

def primaryValue (output : CWE.LockProgressRuntime.Output) : Option Nat :=
  (returnedState output).map (fun state => state.value .primary)

def traceLength (output : CWE.LockProgressRuntime.Output) : Option Nat :=
  (returnedState output).map (fun state => state.trace.length)

def auditLength (output : CWE.LockProgressRuntime.Output) : Nat := output.audit.length

def hasRetainedState (output : CWE.LockProgressRuntime.Output) : Bool :=
  (returnedState output).isSome

def stateFailure (output : CWE.LockProgressRuntime.Output) : Option (Option CWE.SynchronizationRuntime.Failure) :=
  (returnedState output).map (fun state => state.failure)

def stateClock (output : CWE.LockProgressRuntime.Output) : Option Nat :=
  (returnedState output).map (fun state => state.clock)

def lastOccurrence (output : CWE.LockProgressRuntime.Output) : Option Nat :=
  output.audit.getLast?.bind (fun record => record.execution.occurrence)

theorem doubleReleaseInsteadOfOrdered_has_complete_counterexample :
(SourceUnlockUnlockedMutants.doubleReleaseInsteadOfOrdered.perform ordinary) = (⟨.doubleRelease,ordinary,CWE.LockProgressRuntime.runSchedule (.doubleRelease) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.doubleReleaseInsteadOfOrdered.perform ordinary) ≠ (SourceUnlockUnlocked.ordered.perform ordinary) ∧
(SourceUnlockUnlockedMutants.doubleReleaseInsteadOfOrdered.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by
  have projected : outcomeKind (SourceUnlockUnlockedMutants.doubleReleaseInsteadOfOrdered.perform ordinary).evaluation ≠ outcomeKind (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.doubleReleaseInsteadOfOrdered.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation :=
    fun equal => projected (congrArg outcomeKind equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem twoRoundsInsteadOfOrdered_has_complete_counterexample :
(SourceUnlockUnlockedMutants.twoRoundsInsteadOfOrdered.perform ordinary) = (⟨.twoRounds,ordinary,CWE.LockProgressRuntime.runSchedule (.twoRounds) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.twoRoundsInsteadOfOrdered.perform ordinary) ≠ (SourceUnlockUnlocked.ordered.perform ordinary) ∧
(SourceUnlockUnlockedMutants.twoRoundsInsteadOfOrdered.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by
  have projected : primaryValue (SourceUnlockUnlockedMutants.twoRoundsInsteadOfOrdered.perform ordinary).evaluation ≠ primaryValue (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.twoRoundsInsteadOfOrdered.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation :=
    fun equal => projected (congrArg primaryValue equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem eraseInitialTrace_has_complete_counterexample :
(SourceUnlockUnlockedMutants.eraseInitialTrace.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) ({late.initial with trace := []}) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.eraseInitialTrace.perform late) ≠ (SourceUnlockUnlocked.ordered.perform late) ∧
(SourceUnlockUnlockedMutants.eraseInitialTrace.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation := by
  have projected : traceLength (SourceUnlockUnlockedMutants.eraseInitialTrace.perform late).evaluation ≠ traceLength (SourceUnlockUnlocked.ordered.perform late).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.eraseInitialTrace.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation :=
    fun equal => projected (congrArg traceLength equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem eraseAudit_has_complete_counterexample :
(SourceUnlockUnlockedMutants.eraseAudit.perform late) = (⟨.ordered,late,{CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history) with audit := []}⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.eraseAudit.perform late) ≠ (SourceUnlockUnlocked.ordered.perform late) ∧
(SourceUnlockUnlockedMutants.eraseAudit.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation := by
  have projected : auditLength (SourceUnlockUnlockedMutants.eraseAudit.perform late).evaluation ≠ auditLength (SourceUnlockUnlocked.ordered.perform late).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.eraseAudit.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation :=
    fun equal => projected (congrArg auditLength equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem erasePriorAudit_has_complete_counterexample :
(SourceUnlockUnlockedMutants.erasePriorAudit.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) ([])⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.erasePriorAudit.perform late) ≠ (SourceUnlockUnlocked.ordered.perform late) ∧
(SourceUnlockUnlockedMutants.erasePriorAudit.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation := by
  have projected : auditLength (SourceUnlockUnlockedMutants.erasePriorAudit.perform late).evaluation ≠ auditLength (SourceUnlockUnlocked.ordered.perform late).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.erasePriorAudit.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation :=
    fun equal => projected (congrArg auditLength equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem dropRetainedState_has_complete_counterexample :
(SourceUnlockUnlockedMutants.dropRetainedState.perform late) = (⟨.ordered,late,{CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history) with outcome := .error .unsupportedActor none}⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.dropRetainedState.perform late) ≠ (SourceUnlockUnlocked.ordered.perform late) ∧
(SourceUnlockUnlockedMutants.dropRetainedState.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation := by
  have projected : hasRetainedState (SourceUnlockUnlockedMutants.dropRetainedState.perform late).evaluation ≠ hasRetainedState (SourceUnlockUnlocked.ordered.perform late).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.dropRetainedState.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation :=
    fun equal => projected (congrArg hasRetainedState equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem clearFailure_has_complete_counterexample :
(SourceUnlockUnlockedMutants.clearFailure.perform late) = (⟨.ordered,late,{CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history) with outcome := .error .unsupportedActor (some {failedPartial with failure := none})}⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.clearFailure.perform late) ≠ (SourceUnlockUnlocked.ordered.perform late) ∧
(SourceUnlockUnlockedMutants.clearFailure.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation := by
  have projected : stateFailure (SourceUnlockUnlockedMutants.clearFailure.perform late).evaluation ≠ stateFailure (SourceUnlockUnlocked.ordered.perform late).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.clearFailure.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation :=
    fun equal => projected (congrArg stateFailure equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem eraseTrace_has_complete_counterexample :
(SourceUnlockUnlockedMutants.eraseTrace.perform late) = (⟨.ordered,late,{CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history) with outcome := .error .unsupportedActor (some {failedPartial with trace := []})}⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.eraseTrace.perform late) ≠ (SourceUnlockUnlocked.ordered.perform late) ∧
(SourceUnlockUnlockedMutants.eraseTrace.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation := by
  have projected : traceLength (SourceUnlockUnlockedMutants.eraseTrace.perform late).evaluation ≠ traceLength (SourceUnlockUnlocked.ordered.perform late).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.eraseTrace.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation :=
    fun equal => projected (congrArg traceLength equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem clearPartialState_has_complete_counterexample :
(SourceUnlockUnlockedMutants.clearPartialState.perform late) = (⟨.ordered,late,{CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history) with outcome := .error .unsupportedActor (some late.initial)}⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.clearPartialState.perform late) ≠ (SourceUnlockUnlocked.ordered.perform late) ∧
(SourceUnlockUnlockedMutants.clearPartialState.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation := by
  have projected : stateClock (SourceUnlockUnlockedMutants.clearPartialState.perform late).evaluation ≠ stateClock (SourceUnlockUnlocked.ordered.perform late).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.clearPartialState.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation :=
    fun equal => projected (congrArg stateClock equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem resetClock_has_complete_counterexample :
(SourceUnlockUnlockedMutants.resetClock.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) ({ordinary.initial with clock := 0}) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.resetClock.perform ordinary) ≠ (SourceUnlockUnlocked.ordered.perform ordinary) ∧
(SourceUnlockUnlockedMutants.resetClock.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by
  have projected : stateClock (SourceUnlockUnlockedMutants.resetClock.perform ordinary).evaluation ≠ stateClock (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.resetClock.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation :=
    fun equal => projected (congrArg stateClock equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem rewriteOccurrence_has_complete_counterexample :
(SourceUnlockUnlockedMutants.rewriteOccurrence.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) ({ordinary.request with occurrence := ordinary.request.occurrence + 1}) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.rewriteOccurrence.perform ordinary) ≠ (SourceUnlockUnlocked.ordered.perform ordinary) ∧
(SourceUnlockUnlockedMutants.rewriteOccurrence.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by
  have projected : lastOccurrence (SourceUnlockUnlockedMutants.rewriteOccurrence.perform ordinary).evaluation ≠ lastOccurrence (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.rewriteOccurrence.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation :=
    fun equal => projected (congrArg lastOccurrence equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem rewriteCells_has_complete_counterexample :
(SourceUnlockUnlockedMutants.rewriteCells.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) ({ordinary.initial with primaryMutex := {ordinary.initial.primaryMutex with cells := {ordinary.initial.primaryMutex.cells with primary := ordinary.initial.primaryMutex.cells.primary + 100}}}) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.rewriteCells.perform ordinary) ≠ (SourceUnlockUnlocked.ordered.perform ordinary) ∧
(SourceUnlockUnlockedMutants.rewriteCells.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by
  have projected : primaryValue (SourceUnlockUnlockedMutants.rewriteCells.perform ordinary).evaluation ≠ primaryValue (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.rewriteCells.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation :=
    fun equal => projected (congrArg primaryValue equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem unknownActorAsNoop_has_complete_counterexample :
(SourceUnlockUnlockedMutants.unknownActorAsNoop.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule.filter (fun actor => actor < 2)) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform late) = (⟨.ordered,late,CWE.LockProgressRuntime.runSchedule (.ordered) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.unknownActorAsNoop.perform late) ≠ (SourceUnlockUnlocked.ordered.perform late) ∧
(SourceUnlockUnlockedMutants.unknownActorAsNoop.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation := by
  have projected : outcomeKind (SourceUnlockUnlockedMutants.unknownActorAsNoop.perform late).evaluation ≠ outcomeKind (SourceUnlockUnlocked.ordered.perform late).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.unknownActorAsNoop.perform late).evaluation ≠ (SourceUnlockUnlocked.ordered.perform late).evaluation :=
    fun equal => projected (congrArg outcomeKind equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem skipFirstCall_has_complete_counterexample :
(SourceUnlockUnlockedMutants.skipFirstCall.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule.tail) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.skipFirstCall.perform ordinary) ≠ (SourceUnlockUnlocked.ordered.perform ordinary) ∧
(SourceUnlockUnlockedMutants.skipFirstCall.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by
  have projected : stateClock (SourceUnlockUnlockedMutants.skipFirstCall.perform ordinary).evaluation ≠ stateClock (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.skipFirstCall.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation :=
    fun equal => projected (congrArg stateClock equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem denyAll_has_complete_counterexample :
(SourceUnlockUnlockedMutants.denyAll.perform ordinary) = (⟨.ordered,ordinary,⟨.error .inactiveParticipant (some {ordinary.initial with failure := some .inactiveParticipant}), ordinary.history ++ [⟨⟨some ordinary.request.occurrence,some ordinary.initial.clock,none,.error .inactiveParticipant⟩,none,none⟩]⟩⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlocked.ordered.perform ordinary) = (⟨.ordered,ordinary,CWE.LockProgressRuntime.runSchedule (.ordered) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceUnlockUnlocked.Observation) ∧
(SourceUnlockUnlockedMutants.denyAll.perform ordinary) ≠ (SourceUnlockUnlocked.ordered.perform ordinary) ∧
(SourceUnlockUnlockedMutants.denyAll.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by
  have projected : outcomeKind (SourceUnlockUnlockedMutants.denyAll.perform ordinary).evaluation ≠ outcomeKind (SourceUnlockUnlocked.ordered.perform ordinary).evaluation := by decide
  have actualResult : (SourceUnlockUnlockedMutants.denyAll.perform ordinary).evaluation ≠ (SourceUnlockUnlocked.ordered.perform ordinary).evaluation :=
    fun equal => projected (congrArg outcomeKind equal)
  exact ⟨rfl,rfl,fun equal => actualResult (congrArg SourceUnlockUnlocked.Observation.evaluation equal),actualResult⟩

theorem unknownOwnerAsFree_has_complete_counterexample :
(SourceUnlockUnlockedMutants.unknownOwnerAsFree.observeOwnership request CWE.UnlockUnlockedExamples.singleStart .primary (some ⟨some .primary,none,some none⟩) [(900,.error .unknownResource)]) = (.ok true,[(900,.error .unknownResource),(832,.ok ())]) ∧
(SourceUnlockUnlocked.ordered.observeOwnership request CWE.UnlockUnlockedExamples.singleStart .primary (some ⟨some .primary,none,some none⟩) [(900,.error .unknownResource)]) = (.error .unknownFirstOwner,[(900,.error .unknownResource),(832,.error .unknownFirstOwner)]) ∧
(SourceUnlockUnlockedMutants.unknownOwnerAsFree.observeOwnership request CWE.UnlockUnlockedExamples.singleStart .primary (some ⟨some .primary,none,some none⟩) [(900,.error .unknownResource)]) ≠ (SourceUnlockUnlocked.ordered.observeOwnership request CWE.UnlockUnlockedExamples.singleStart .primary (some ⟨some .primary,none,some none⟩) [(900,.error .unknownResource)]) := by
  refine ⟨rfl,rfl,?_⟩
  intro equal
  have contradiction := congrArg Prod.fst equal
  change Except.ok true = Except.error CWE.UnlockUnlocked.OwnershipFailure.unknownFirstOwner at contradiction
  cases contradiction

theorem dropOwnershipLog_has_complete_counterexample :
(SourceUnlockUnlockedMutants.dropOwnershipLog.observeOwnership request CWE.UnlockUnlockedExamples.singleStart .primary (some ⟨some .primary,none,some none⟩) [(900,.error .unknownResource)]) = (.error .unknownFirstOwner,[]) ∧
(SourceUnlockUnlocked.ordered.observeOwnership request CWE.UnlockUnlockedExamples.singleStart .primary (some ⟨some .primary,none,some none⟩) [(900,.error .unknownResource)]) = (.error .unknownFirstOwner,[(900,.error .unknownResource),(832,.error .unknownFirstOwner)]) ∧
(SourceUnlockUnlockedMutants.dropOwnershipLog.observeOwnership request CWE.UnlockUnlockedExamples.singleStart .primary (some ⟨some .primary,none,some none⟩) [(900,.error .unknownResource)]) ≠ (SourceUnlockUnlocked.ordered.observeOwnership request CWE.UnlockUnlockedExamples.singleStart .primary (some ⟨some .primary,none,some none⟩) [(900,.error .unknownResource)]) := by
  refine ⟨rfl,rfl,?_⟩
  intro equal
  have contradiction : (0 : Nat) = 2 := congrArg (fun result => result.2.length) equal
  cases contradiction

theorem unknownExecutionAsSuccess_has_complete_counterexample :
(SourceUnlockUnlockedMutants.unknownExecutionAsSuccess.observeExecution request [0] [] none [(900,.error .unknownState)]) = (.ok (CWE.LockProgressRuntime.perform .ordered (some request) [0] []),[(900,.error .unknownState),(832,.observed)]) ∧
(SourceUnlockUnlocked.ordered.observeExecution request [0] [] none [(900,.error .unknownState)]) = (.error .unknownOutput,[(900,.error .unknownState),(832,.error .unknownOutput)]) ∧
(SourceUnlockUnlockedMutants.unknownExecutionAsSuccess.observeExecution request [0] [] none [(900,.error .unknownState)]) ≠ (SourceUnlockUnlocked.ordered.observeExecution request [0] [] none [(900,.error .unknownState)]) := by
  refine ⟨rfl,rfl,?_⟩
  intro equal
  have contradiction := congrArg Prod.fst equal
  change Except.ok (CWE.LockProgressRuntime.perform .ordered (some request) [0] []) = Except.error CWE.SynchronizationRuntime.ObservationFailure.unknownOutput at contradiction
  cases contradiction

/-! Identity-only mismatch is rejection-only; actual Output is equal. -/
theorem label_only_has_unchanged_output :
(SourceUnlockUnlockedMutants.labelOnly.perform ordinary).evaluation = (SourceUnlockUnlocked.ordered.perform ordinary).evaluation ∧
(SourceUnlockUnlockedMutants.labelOnly.perform ordinary).source = ordinary ∧
(SourceUnlockUnlockedMutants.labelOnly.perform ordinary).program = .doubleRelease ∧
SourceUnlockUnlockedMutants.labelOnly.program ≠ SourceUnlockUnlocked.ordered.program := by exact ⟨rfl,rfl,rfl,by decide⟩
end SourceUnlockUnlockedCounterexamples
