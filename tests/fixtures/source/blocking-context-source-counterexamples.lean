namespace SourceBlockingContextCounterexamples
open CWE CWE.SynchronizationRuntime SourceBlockingContext SourceBlockingContextExamples
def stateProjection {α : Type} (get : Machine → α) (output : SourceBlockingContext.Output) : Option α :=
  match output.outcome with
  | .executed state => some (get state)
  | .error _ retained => retained.map get

def errorKind (output : SourceBlockingContext.Output) : Option Failure :=
  match output.outcome with | .executed _ => none | .error reason _ => some reason

def lastOccurrence (output : SourceBlockingContext.Output) : Option Nat :=
  output.audit.getLast?.bind Audit.occurrence

theorem synchronousInsteadOfAtomic_has_complete_counterexample :
(SourceBlockingContextMutants.synchronousInsteadOfAtomic.perform ordinary) = (⟨.reference,ordinary,CWE.SynchronizationRuntime.runSchedule (.reference) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.synchronousInsteadOfAtomic.perform ordinary) ≠ (SourceBlockingContext.atomic.perform ordinary) ∧
(SourceBlockingContextMutants.synchronousInsteadOfAtomic.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
  have different : (SourceBlockingContextMutants.synchronousInsteadOfAtomic.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.cells.primary)) same
    have impossible : (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContextMutants.synchronousInsteadOfAtomic.perform ordinary).evaluation) ≠ (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContext.atomic.perform ordinary).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem noLockInsteadOfAtomic_has_complete_counterexample :
(SourceBlockingContextMutants.noLockInsteadOfAtomic.perform ordinary) = (⟨.missing,ordinary,CWE.SynchronizationRuntime.runSchedule (.missing) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.noLockInsteadOfAtomic.perform ordinary) ≠ (SourceBlockingContext.atomic.perform ordinary) ∧
(SourceBlockingContextMutants.noLockInsteadOfAtomic.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
  have different : (SourceBlockingContextMutants.noLockInsteadOfAtomic.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.cells.primary)) same
    have impossible : (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContextMutants.noLockInsteadOfAtomic.perform ordinary).evaluation) ≠ (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContext.atomic.perform ordinary).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem eraseInitialTrace_has_complete_counterexample :
(SourceBlockingContextMutants.eraseInitialTrace.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) ({late.initial with trace := []}) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.eraseInitialTrace.perform late) ≠ (SourceBlockingContext.atomic.perform late) ∧
(SourceBlockingContextMutants.eraseInitialTrace.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
  have different : (SourceBlockingContextMutants.eraseInitialTrace.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.trace.length)) same
    have impossible : (stateProjection (fun state => state.trace.length)) ((SourceBlockingContextMutants.eraseInitialTrace.perform late).evaluation) ≠ (stateProjection (fun state => state.trace.length)) ((SourceBlockingContext.atomic.perform late).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem eraseAudit_has_complete_counterexample :
(SourceBlockingContextMutants.eraseAudit.perform late) = (⟨.atomic,late,{CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history) with audit := []}⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.eraseAudit.perform late) ≠ (SourceBlockingContext.atomic.perform late) ∧
(SourceBlockingContextMutants.eraseAudit.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
  have different : (SourceBlockingContextMutants.eraseAudit.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
    intro same
    have small := congrArg (fun output : SourceBlockingContext.Output => output.audit.length) same
    have impossible : (fun output : SourceBlockingContext.Output => output.audit.length) ((SourceBlockingContextMutants.eraseAudit.perform late).evaluation) ≠ (fun output : SourceBlockingContext.Output => output.audit.length) ((SourceBlockingContext.atomic.perform late).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem erasePriorAudit_has_complete_counterexample :
(SourceBlockingContextMutants.erasePriorAudit.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) ([])⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.erasePriorAudit.perform late) ≠ (SourceBlockingContext.atomic.perform late) ∧
(SourceBlockingContextMutants.erasePriorAudit.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
  have different : (SourceBlockingContextMutants.erasePriorAudit.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
    intro same
    have small := congrArg (fun output : SourceBlockingContext.Output => output.audit.length) same
    have impossible : (fun output : SourceBlockingContext.Output => output.audit.length) ((SourceBlockingContextMutants.erasePriorAudit.perform late).evaluation) ≠ (fun output : SourceBlockingContext.Output => output.audit.length) ((SourceBlockingContext.atomic.perform late).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem dropRetainedState_has_complete_counterexample :
(SourceBlockingContextMutants.dropRetainedState.perform late) = (⟨.atomic,late,{CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history) with outcome := .error .unsupportedActor none}⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.dropRetainedState.perform late) ≠ (SourceBlockingContext.atomic.perform late) ∧
(SourceBlockingContextMutants.dropRetainedState.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
  have different : (SourceBlockingContextMutants.dropRetainedState.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.clock)) same
    have impossible : (stateProjection (fun state => state.clock)) ((SourceBlockingContextMutants.dropRetainedState.perform late).evaluation) ≠ (stateProjection (fun state => state.clock)) ((SourceBlockingContext.atomic.perform late).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem erasePreexistingFailure_has_complete_counterexample :
(SourceBlockingContextMutants.erasePreexistingFailure.perform halted) = (⟨.atomic,halted,CWE.SynchronizationRuntime.runSchedule (.atomic) (halted.request) (halted.schedule) ({halted.initial with failure := none}) (halted.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform halted) = (⟨.atomic,halted,CWE.SynchronizationRuntime.runSchedule (.atomic) (halted.request) (halted.schedule) (halted.initial) (halted.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.erasePreexistingFailure.perform halted) ≠ (SourceBlockingContext.atomic.perform halted) ∧
(SourceBlockingContextMutants.erasePreexistingFailure.perform halted).evaluation ≠ (SourceBlockingContext.atomic.perform halted).evaluation := by
  have different : (SourceBlockingContextMutants.erasePreexistingFailure.perform halted).evaluation ≠ (SourceBlockingContext.atomic.perform halted).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.failure)) same
    have impossible : (stateProjection (fun state => state.failure)) ((SourceBlockingContextMutants.erasePreexistingFailure.perform halted).evaluation) ≠ (stateProjection (fun state => state.failure)) ((SourceBlockingContext.atomic.perform halted).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem eraseTrace_has_complete_counterexample :
(SourceBlockingContextMutants.eraseTrace.perform late) = (⟨.atomic,late,{CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history) with outcome := .error .unsupportedActor (some {«partial» with trace := []})}⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.eraseTrace.perform late) ≠ (SourceBlockingContext.atomic.perform late) ∧
(SourceBlockingContextMutants.eraseTrace.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
  have different : (SourceBlockingContextMutants.eraseTrace.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.trace.length)) same
    have impossible : (stateProjection (fun state => state.trace.length)) ((SourceBlockingContextMutants.eraseTrace.perform late).evaluation) ≠ (stateProjection (fun state => state.trace.length)) ((SourceBlockingContext.atomic.perform late).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem clearPartialState_has_complete_counterexample :
(SourceBlockingContextMutants.clearPartialState.perform late) = (⟨.atomic,late,{CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history) with outcome := .error .unsupportedActor (some late.initial)}⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.clearPartialState.perform late) ≠ (SourceBlockingContext.atomic.perform late) ∧
(SourceBlockingContextMutants.clearPartialState.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
  have different : (SourceBlockingContextMutants.clearPartialState.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.cells.primary)) same
    have impossible : (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContextMutants.clearPartialState.perform late).evaluation) ≠ (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContext.atomic.perform late).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem resetClock_has_complete_counterexample :
(SourceBlockingContextMutants.resetClock.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) ({ordinary.initial with clock := 0}) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.resetClock.perform ordinary) ≠ (SourceBlockingContext.atomic.perform ordinary) ∧
(SourceBlockingContextMutants.resetClock.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
  have different : (SourceBlockingContextMutants.resetClock.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.clock)) same
    have impossible : (stateProjection (fun state => state.clock)) ((SourceBlockingContextMutants.resetClock.perform ordinary).evaluation) ≠ (stateProjection (fun state => state.clock)) ((SourceBlockingContext.atomic.perform ordinary).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem rewriteOccurrence_has_complete_counterexample :
(SourceBlockingContextMutants.rewriteOccurrence.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) ({ordinary.request with occurrence := ordinary.request.occurrence + 1}) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.rewriteOccurrence.perform ordinary) ≠ (SourceBlockingContext.atomic.perform ordinary) ∧
(SourceBlockingContextMutants.rewriteOccurrence.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
  have different : (SourceBlockingContextMutants.rewriteOccurrence.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
    intro same
    have small := congrArg (lastOccurrence) same
    have impossible : (lastOccurrence) ((SourceBlockingContextMutants.rewriteOccurrence.perform ordinary).evaluation) ≠ (lastOccurrence) ((SourceBlockingContext.atomic.perform ordinary).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem rewriteCells_has_complete_counterexample :
(SourceBlockingContextMutants.rewriteCells.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) ({ordinary.initial with cells := {ordinary.initial.cells with primary := ordinary.initial.cells.primary + 100}}) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.rewriteCells.perform ordinary) ≠ (SourceBlockingContext.atomic.perform ordinary) ∧
(SourceBlockingContextMutants.rewriteCells.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
  have different : (SourceBlockingContextMutants.rewriteCells.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.cells.primary)) same
    have impossible : (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContextMutants.rewriteCells.perform ordinary).evaluation) ≠ (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContext.atomic.perform ordinary).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem unknownActorAsNoop_has_complete_counterexample :
(SourceBlockingContextMutants.unknownActorAsNoop.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule.filter (fun actor => actor < 2)) (late.initial) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform late) = (⟨.atomic,late,CWE.SynchronizationRuntime.runSchedule (.atomic) (late.request) (late.schedule) (late.initial) (late.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.unknownActorAsNoop.perform late) ≠ (SourceBlockingContext.atomic.perform late) ∧
(SourceBlockingContextMutants.unknownActorAsNoop.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
  have different : (SourceBlockingContextMutants.unknownActorAsNoop.perform late).evaluation ≠ (SourceBlockingContext.atomic.perform late).evaluation := by
    intro same
    have small := congrArg (errorKind) same
    have impossible : (errorKind) ((SourceBlockingContextMutants.unknownActorAsNoop.perform late).evaluation) ≠ (errorKind) ((SourceBlockingContext.atomic.perform late).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem skipFirstCall_has_complete_counterexample :
(SourceBlockingContextMutants.skipFirstCall.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule.tail) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.skipFirstCall.perform ordinary) ≠ (SourceBlockingContext.atomic.perform ordinary) ∧
(SourceBlockingContextMutants.skipFirstCall.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
  have different : (SourceBlockingContextMutants.skipFirstCall.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
    intro same
    have small := congrArg (stateProjection (fun state => state.cells.primary)) same
    have impossible : (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContextMutants.skipFirstCall.perform ordinary).evaluation) ≠ (stateProjection (fun state => state.cells.primary)) ((SourceBlockingContext.atomic.perform ordinary).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem denyAll_has_complete_counterexample :
(SourceBlockingContextMutants.denyAll.perform ordinary) = (⟨.atomic,ordinary,⟨.error .inactiveParticipant (some {ordinary.initial with failure := some .inactiveParticipant}), ordinary.history ++ [⟨some ordinary.request.occurrence,some ordinary.initial.clock,none,.error .inactiveParticipant⟩]⟩⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContext.atomic.perform ordinary) = (⟨.atomic,ordinary,CWE.SynchronizationRuntime.runSchedule (.atomic) (ordinary.request) (ordinary.schedule) (ordinary.initial) (ordinary.history)⟩ : SourceBlockingContext.Observation) ∧
(SourceBlockingContextMutants.denyAll.perform ordinary) ≠ (SourceBlockingContext.atomic.perform ordinary) ∧
(SourceBlockingContextMutants.denyAll.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
  have different : (SourceBlockingContextMutants.denyAll.perform ordinary).evaluation ≠ (SourceBlockingContext.atomic.perform ordinary).evaluation := by
    intro same
    have small := congrArg (errorKind) same
    have impossible : (errorKind) ((SourceBlockingContextMutants.denyAll.perform ordinary).evaluation) ≠ (errorKind) ((SourceBlockingContext.atomic.perform ordinary).evaluation) := by decide
    exact impossible small
  exact ⟨rfl,rfl,(fun same => different (congrArg SourceBlockingContext.Observation.evaluation same)),different⟩

theorem unknownDesignAsApproved_has_complete_counterexample :
(SourceBlockingContextMutants.unknownDesignAsApproved.observeDesign 1322 design none [(900,.error .unknownThreadModel)]) = (.ok design,[(900,.error .unknownThreadModel),(1322,.ok ())]) ∧
(SourceBlockingContext.atomic.observeDesign 1322 design none [(900,.error .unknownThreadModel)]) = (.error .unknownDesign,[(900,.error .unknownThreadModel),(1322,.error .unknownDesign)]) ∧
(SourceBlockingContextMutants.unknownDesignAsApproved.observeDesign 1322 design none [(900,.error .unknownThreadModel)]) ≠ (SourceBlockingContext.atomic.observeDesign 1322 design none [(900,.error .unknownThreadModel)]) := by
  refine ⟨rfl,rfl,?_⟩
  intro same
  have result := congrArg Prod.fst same
  change (Except.ok design : Except CWE.BlockingContext.DesignFailure CWE.BlockingContext.Design) = .error .unknownDesign at result
  cases result

theorem dropDesignLog_has_complete_counterexample :
(SourceBlockingContextMutants.dropDesignLog.observeDesign 1322 design none [(900,.error .unknownThreadModel)]) = (.error .unknownDesign,[]) ∧
(SourceBlockingContext.atomic.observeDesign 1322 design none [(900,.error .unknownThreadModel)]) = (.error .unknownDesign,[(900,.error .unknownThreadModel),(1322,.error .unknownDesign)]) ∧
(SourceBlockingContextMutants.dropDesignLog.observeDesign 1322 design none [(900,.error .unknownThreadModel)]) ≠ (SourceBlockingContext.atomic.observeDesign 1322 design none [(900,.error .unknownThreadModel)]) := by
  refine ⟨rfl,rfl,?_⟩
  intro same
  have history := congrArg (fun result : Except CWE.BlockingContext.DesignFailure CWE.BlockingContext.Design × CWE.BlockingContext.DesignHistory => result.2.length) same
  change 0 = 2 at history
  cases history

theorem unknownExecutionAsSuccess_has_complete_counterexample :
(SourceBlockingContextMutants.unknownExecutionAsSuccess.observeExecution request [0] [] none [(900,.error .unknownState)]) = (.ok (CWE.SynchronizationRuntime.perform .atomic (some request) [0] []),[(900,.error .unknownState),(1322,.observed)]) ∧
(SourceBlockingContext.atomic.observeExecution request [0] [] none [(900,.error .unknownState)]) = (.error .unknownOutput,[(900,.error .unknownState),(1322,.error .unknownOutput)]) ∧
(SourceBlockingContextMutants.unknownExecutionAsSuccess.observeExecution request [0] [] none [(900,.error .unknownState)]) ≠ (SourceBlockingContext.atomic.observeExecution request [0] [] none [(900,.error .unknownState)]) := by
  refine ⟨rfl,rfl,?_⟩
  intro same
  have result := congrArg Prod.fst same
  change (Except.ok (CWE.SynchronizationRuntime.perform .atomic (some request) [0] []) : Except CWE.SynchronizationRuntime.ObservationFailure CWE.SynchronizationRuntime.Output) = .error .unknownOutput at result
  cases result

/-! Identity-only mismatch is rejection-only; actual Output is equal by reflexivity. -/
theorem label_only_has_unchanged_output :
(SourceBlockingContextMutants.labelOnly.perform ordinary).evaluation = (SourceBlockingContext.atomic.perform ordinary).evaluation ∧
(SourceBlockingContextMutants.labelOnly.perform ordinary).source = ordinary ∧
(SourceBlockingContextMutants.labelOnly.perform ordinary).program = .reference ∧
SourceBlockingContextMutants.labelOnly.program ≠ SourceBlockingContext.atomic.program := by
  refine ⟨rfl,rfl,rfl,?_⟩
  decide
theorem worker_label_only_has_unchanged_output :
(SourceBlockingContextMutants.workerLabelOnly.perform ordinary).evaluation = (SourceBlockingContext.atomic.perform ordinary).evaluation ∧
(SourceBlockingContextMutants.workerLabelOnly.perform ordinary).source.design.placement = .worker ∧
ordinary.design.placement = .inlineLoop ∧
(SourceBlockingContextMutants.workerLabelOnly.perform ordinary).source ≠ ordinary := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro same
  have placement := congrArg (fun input : SourceBlockingContext.Input => input.design.placement) same
  change CWE.BlockingContext.Placement.worker = CWE.BlockingContext.Placement.inlineLoop at placement
  cases placement
end SourceBlockingContextCounterexamples
