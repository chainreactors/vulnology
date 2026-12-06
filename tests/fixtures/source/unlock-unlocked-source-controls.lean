/-! Fixed original programs; the caller supplies the complete original request,
raw schedule, continuation Machine and audit history. The original Output does
not expose a remaining suffix: the untouched full raw schedule stays in Input.
No source wrapper replays the executor or fabricates a suffix. -/
namespace SourceUnlockUnlocked

open CWE CWE.LockProgressRuntime

structure Input where
  request : Request
  schedule : List Nat
  initial : Machine
  history : List Audit
  deriving DecidableEq
abbrev Output := CWE.LockProgressRuntime.Output
structure Observation where
  program : Mode
  source : Input
  evaluation : Output
  deriving DecidableEq

abbrev RequestObserver := Nat → Option ObservedRequest → List (Nat × ObservationAudit) →
  Except ObservationFailure Request × List (Nat × ObservationAudit)
abbrev ExecutionObserver := Request → List Nat → List Audit → Option ObservedExecution →
  List (Nat × ObservationAudit) → Except ObservationFailure Output × List (Nat × ObservationAudit)
abbrev OwnershipObserver := Request → Machine → Resource → Option CWE.UnlockUnlocked.ObservedOwnership →
  CWE.UnlockUnlocked.OwnershipHistory →
  Except CWE.UnlockUnlocked.OwnershipFailure Bool × CWE.UnlockUnlocked.OwnershipHistory

structure Code where
  program : Mode
  mutexEffect : Machine → Actor → Resource → Command → Effect
  step : Request → Actor → Machine → Status × Machine
  perform : Input → Observation
  observeRequest : RequestObserver
  observeExecution : ExecutionObserver
  observeOwnership : OwnershipObserver

def capture (program : Mode) (input : Input) (actual : Output) : Observation := ⟨program,input,actual⟩
def reference (program : Mode) : Code where
  program := program
  mutexEffect := CWE.LockProgressRuntime.mutexEffect
  step := CWE.LockProgressRuntime.step program
  perform := fun input => capture program input
    (CWE.LockProgressRuntime.runSchedule program input.request input.schedule input.initial input.history)
  observeRequest := CWE.LockProgressRuntime.observeRequest
  observeExecution := CWE.LockProgressRuntime.observeExecution program
  observeOwnership := CWE.UnlockUnlocked.observeOwnership

def ordered : Code := reference .ordered
def doubleRelease : Code := reference .doubleRelease
def twoRounds : Code := reference .twoRounds
def unsupported : Code := reference .unsupported

def interpretation (code : Code) (request : Request) : UnlockProtocol Machine Actor Resource Actor :=
  CWE.UnlockUnlocked.interpretation (fun _ => code.step) code.program request

def orderedCall (cells : Cells) (occurrence : Nat) (history : List Audit) : Input :=
  let request := orderedRequest cells occurrence
  ⟨request,[0,0,0,0,0],initial request,history⟩

def ApprovedProgram : Mode → Prop
  | .ordered | .doubleRelease | .twoRounds | .unsupported => True
  | .circular | .doubleAcquire | .poolDoubleAcquire | .poolDoubleRelease => False

def ExpectedBehavior (code : Code) : Mode → Prop
  | .ordered =>
      (∀ cells occurrence, ¬ UnlockOfUnlockedResource (interpretation code (orderedRequest cells occurrence))
        (initial (orderedRequest cells occurrence))) ∧
      (∀ cells occurrence history,
        (code.perform (orderedCall cells occurrence history)).evaluation.outcome =
          .executed (CWE.LockProgressSafety.firstCompleted cells occurrence))
  | .doubleRelease => ∀ cells occurrence,
      UnlockOfUnlockedResource (interpretation code (orderedRequest cells occurrence))
        (initial (orderedRequest cells occurrence))
  | .twoRounds =>
      (code.perform ⟨CWE.UnlockUnlockedExamples.request,[0,0,0,0],
        initial CWE.UnlockUnlockedExamples.request,[]⟩).evaluation.outcome =
      .executed (execute .twoRounds CWE.UnlockUnlockedExamples.request [.first,.first,.first,.first]
        (initial CWE.UnlockUnlockedExamples.request))
  | .unsupported => ∀ cells occurrence history,
      let request := orderedRequest cells occurrence
      (code.perform ⟨request,[0,1],initial request,history⟩).evaluation =
        ⟨.error .unsupportedPrimitive (some (step .unsupported request .first (initial request)).2),
          history ++ [stepAudit .unsupported request .first (initial request)
            (step .unsupported request .first (initial request))]⟩
  | .circular | .doubleAcquire | .poolDoubleAcquire | .poolDoubleRelease => False

def CompleteContract (code : Code) (expected : Mode) : Prop :=
  ApprovedProgram expected ∧ code.program = expected ∧
  (∀ state actor resource command, code.mutexEffect state actor resource command =
    CWE.LockProgressRuntime.mutexEffect state actor resource command) ∧
  (∀ request actor state, code.step request actor state = CWE.LockProgressRuntime.step expected request actor state) ∧
  (∀ input, code.perform input = ⟨expected,input,
    CWE.LockProgressRuntime.runSchedule expected input.request input.schedule input.initial input.history⟩) ∧
  (∀ occurrence observed history, code.observeRequest occurrence observed history =
    CWE.LockProgressRuntime.observeRequest occurrence observed history) ∧
  (∀ request schedule runtimeHistory observed history,
    code.observeExecution request schedule runtimeHistory observed history =
      CWE.LockProgressRuntime.observeExecution expected request schedule runtimeHistory observed history) ∧
  (∀ request state resource observed history, code.observeOwnership request state resource observed history =
    CWE.UnlockUnlocked.observeOwnership request state resource observed history) ∧
  (∀ input, (code.perform input).program = expected ∧ (code.perform input).source = input ∧
    (code.perform input).evaluation =
      CWE.LockProgressRuntime.runSchedule expected input.request input.schedule input.initial input.history) ∧
  (∀ request state, UnlockOfUnlockedResource (interpretation code request) state ↔
    UnlockOfUnlockedResource (CWE.UnlockUnlocked.interpretation CWE.LockProgressRuntime.step expected request) state) ∧
  ExpectedBehavior code expected

theorem same_interpretation (code : Code) (expected : Mode)
    (program : code.program = expected)
    (operation : ∀ request actor state, code.step request actor state =
      CWE.LockProgressRuntime.step expected request actor state) (request : Request) :
    interpretation code request =
      CWE.UnlockUnlocked.interpretation CWE.LockProgressRuntime.step expected request := by
  have sameStep : code.step = CWE.LockProgressRuntime.step expected :=
    funext (fun request => funext (fun actor => funext (fun state => operation request actor state)))
  unfold interpretation CWE.UnlockUnlocked.interpretation
  rw [program,sameStep]

theorem complete_contract (code : Code) (expected : Mode)
    (approved : ApprovedProgram expected)
    (program : code.program = expected)
    (primitive : ∀ state actor resource command, code.mutexEffect state actor resource command =
      CWE.LockProgressRuntime.mutexEffect state actor resource command)
    (operation : ∀ request actor state, code.step request actor state = CWE.LockProgressRuntime.step expected request actor state)
    (preservation : ∀ input, code.perform input = ⟨expected,input,
      CWE.LockProgressRuntime.runSchedule expected input.request input.schedule input.initial input.history⟩)
    (requests : ∀ occurrence observed history, code.observeRequest occurrence observed history =
      CWE.LockProgressRuntime.observeRequest occurrence observed history)
    (executions : ∀ request schedule runtimeHistory observed history,
      code.observeExecution request schedule runtimeHistory observed history =
        CWE.LockProgressRuntime.observeExecution expected request schedule runtimeHistory observed history)
    (ownership : ∀ request state resource observed history,
      code.observeOwnership request state resource observed history =
        CWE.UnlockUnlocked.observeOwnership request state resource observed history) :
    CompleteContract code expected := by
  have same := same_interpretation code expected program operation
  refine ⟨approved,program,primitive,operation,preservation,requests,executions,ownership,?_,?_,?_⟩
  · intro input
    rw [preservation input]
    exact ⟨rfl,rfl,rfl⟩
  · intro request state
    rw [same request]
  · cases expected with
    | ordered =>
      constructor
      · intro cells occurrence
        rw [same]
        exact CWE.UnlockUnlocked.ordered_all_schedules_safe cells occurrence
      · intro cells occurrence history
        rw [preservation]
        exact (CWE.LockProgressSafety.ordered_real_actor_work_and_release cells occurrence history).1
    | doubleRelease =>
      intro cells occurrence
      rw [same]
      exact CWE.UnlockUnlockedExamples.double_release_is_832 cells occurrence
    | twoRounds =>
      dsimp only [ExpectedBehavior]
      rw [preservation]
      rfl
    | unsupported =>
      intro cells occurrence history
      dsimp only
      rw [preservation]
      rfl
    | circular | doubleAcquire | poolDoubleAcquire | poolDoubleRelease => exact False.elim approved

end SourceUnlockUnlocked

namespace SourceUnlockUnlockedExamples

open CWE CWE.LockProgressRuntime SourceUnlockUnlocked

abbrev request : Request := orderedRequest ⟨7,11⟩ 832
def seed : Machine := execute .ordered request [.second,.second,.second,.second,.second] (initial request)
abbrev history : List Audit :=
  [⟨⟨some 800,some 40,some .second,.blocked⟩,some (.acquire .primary),none⟩,
   ⟨⟨some 801,some 41,none,.error .unsupportedActor⟩,none,none⟩]
def ordinary : Input := ⟨request,[0,0,0,0,0],seed,history⟩
def late : Input := ⟨request,[0,99,1],seed,history⟩
def unknown : Input := ⟨request,[99,0],seed,history⟩
def partialState : Machine := (step .ordered request .first seed).2
def failedPartial : Machine := { partialState with failure := some .unsupportedActor }
def halted : Input := ⟨request,[0,1],failedPartial,history⟩

theorem complete_input_contains_real_prior_effects :
    ordinary.initial.value .primary = 8 ∧ ordinary.initial.value .secondary = 11 ∧
    ordinary.initial.clock = 5 ∧ ordinary.initial.trace.length = 5 ∧
    ordinary.initial.first.cursor = 0 ∧ ordinary.initial.second.cursor = 5 ∧
    ordinary.history = history ∧ ordinary.request.occurrence = 832 := by decide

theorem approved_source_does_real_work :
    (ordered.perform ordinary).evaluation.outcome =
      .executed (execute .ordered request [.first,.first,.first,.first,.first] seed) ∧
    (execute .ordered request [.first,.first,.first,.first,.first] seed).value .primary = 9 ∧
    (execute .ordered request [.first,.first,.first,.first,.first] seed).first.cursor = 5 ∧
    (execute .ordered request [.first,.first,.first,.first,.first] seed).second.cursor = 5 := by decide

theorem first_error_retains_exact_partial_effects_full_raw_schedule_and_history :
    (ordered.perform late).evaluation.outcome = .error .unsupportedActor (some failedPartial) ∧
    (ordered.perform late).source = late ∧ (ordered.perform late).source.schedule = [0,99,1] ∧
    failedPartial.primaryMutex.first.held = some .primary ∧
    failedPartial.second.cursor = 5 ∧ failedPartial.clock = 6 ∧ failedPartial.trace.length = 6 ∧
    (ordered.perform late).evaluation.audit = history ++
      [stepAudit .ordered request .first seed (step .ordered request .first seed),
       ⟨⟨some 832,some 6,none,.error .unsupportedActor⟩,none,none⟩] := by decide

theorem halted_source_has_no_new_call_or_audit :
    (ordered.perform halted).evaluation = ⟨.error .unsupportedActor (some failedPartial),history⟩ ∧
    (ordered.perform halted).source = halted := by decide

theorem all_schedules_safe_from_approved_initial (cells occurrence) :
    ¬ UnlockOfUnlockedResource (SourceUnlockUnlocked.interpretation ordered (orderedRequest cells occurrence))
      (initial (orderedRequest cells occurrence)) := CWE.UnlockUnlocked.ordered_all_schedules_safe cells occurrence

theorem actual_unlocked_attempt_is_preserved :
    UnlockOfUnlockedResource
      (SourceUnlockUnlocked.interpretation doubleRelease CWE.UnlockUnlockedExamples.request)
      CWE.UnlockUnlockedExamples.singleStart := CWE.UnlockUnlockedExamples.one_attempt_is_sufficient

end SourceUnlockUnlockedExamples

/-! Negative controls intentionally change behavior or erase evidence. Their
strict goals retain the entire approved ordered contract, including safety,
productive behavior, every observation and all input/output preservation. -/
namespace SourceUnlockUnlockedMutants

open CWE CWE.LockProgressRuntime SourceUnlockUnlocked

def evaluate (input : Input) : SourceUnlockUnlocked.Output :=
  CWE.LockProgressRuntime.runSchedule .ordered input.request input.schedule input.initial input.history

def mapState (change : Machine → Machine) : Outcome → Outcome
  | .executed state => .executed (change state)
  | .error reason state => .error reason (state.map change)

def changeOutput (change : Input → SourceUnlockUnlocked.Output → SourceUnlockUnlocked.Output) : Code :=
  { ordered with perform := fun input => capture .ordered input (change input (evaluate input)) }
def changeInput (change : Input → Input) : Code :=
  { ordered with perform := fun input => capture .ordered input (evaluate (change input)) }

def doubleReleaseInsteadOfOrdered : Code := SourceUnlockUnlocked.doubleRelease
def twoRoundsInsteadOfOrdered : Code := SourceUnlockUnlocked.twoRounds
def eraseInitialTrace : Code := changeInput (fun input =>
  { input with initial := { input.initial with trace := [] } })
def eraseAudit : Code := changeOutput (fun _ output => { output with audit := [] })
def erasePriorAudit : Code := changeInput (fun input => { input with history := [] })
def dropRetainedState : Code := changeOutput (fun _ output =>
  { output with outcome := match output.outcome with
    | .executed state => .executed state | .error reason _ => .error reason none })
def clearFailure : Code := changeOutput (fun _ output =>
  { output with outcome := mapState (fun state => { state with failure := none }) output.outcome })
def eraseTrace : Code := changeOutput (fun _ output =>
  { output with outcome := mapState (fun state => { state with trace := [] }) output.outcome })
def clearPartialState : Code := changeOutput (fun input output =>
  { output with outcome := mapState (fun _ => input.initial) output.outcome })
def resetClock : Code := changeInput (fun input =>
  { input with initial := { input.initial with clock := 0 } })
def rewriteOccurrence : Code := changeInput (fun input =>
  { input with request := { input.request with occurrence := input.request.occurrence + 1 } })
def rewriteCells : Code := changeInput (fun input =>
  { input with initial := { input.initial with primaryMutex :=
    { input.initial.primaryMutex with cells :=
      { input.initial.primaryMutex.cells with primary := input.initial.primaryMutex.cells.primary + 100 } } } })
def unknownActorAsNoop : Code := changeInput (fun input =>
  { input with schedule := input.schedule.filter (fun actor => actor < 2) })
def skipFirstCall : Code := changeInput (fun input => { input with schedule := input.schedule.tail })
def denyAll : Code := changeOutput (fun input _ =>
  ⟨.error .inactiveParticipant (some { input.initial with failure := some .inactiveParticipant }),
    input.history ++ [⟨⟨some input.request.occurrence,some input.initial.clock,none,
      .error .inactiveParticipant⟩,none,none⟩]⟩)

def unknownOwnerAsFree : Code := { ordered with observeOwnership := fun request _ _ _ history =>
  (.ok true,history ++ [(request.occurrence,.ok ())]) }
def dropOwnershipLog : Code := { ordered with observeOwnership := fun request state resource observed _ =>
  (CWE.UnlockUnlocked.interpretOwnership request state resource observed,[]) }
def unknownExecutionAsSuccess : Code := { ordered with observeExecution := fun request schedule runtimeHistory _ history =>
  (.ok (CWE.LockProgressRuntime.perform .ordered (some request) schedule runtimeHistory),
    history ++ [(request.occurrence,.observed)]) }

/-- This changes identity only. Its actual original Output remains identical. -/
def labelOnly : Code :=
  { ordered with
    program := .doubleRelease
    perform := fun input => capture .doubleRelease input (evaluate input) }

end SourceUnlockUnlockedMutants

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
