/-! Fixed original source programs with a complete raw caller. Product design
is independent caller evidence, never inferred from the number of trace actors.
The wrapper invokes original runSchedule once and preserves the original API's
exact Outcome, including its legacy halted/empty .executed with state.failure.
Original Output has no suffix field; the full raw schedule remains in Input. -/
namespace SourceBlockingContext

open CWE CWE.SynchronizationRuntime CWE.BlockingContext

structure Input where
  request : Request
  design : Design
  schedule : List Nat
  initial : Machine
  history : List Audit
  deriving DecidableEq
abbrev Output := CWE.SynchronizationRuntime.Output
structure Observation where
  program : Mode
  source : Input
  evaluation : Output
  deriving DecidableEq

abbrev RequestObserver := Nat → Option ObservedRequest → List (Nat × ObservationAudit) →
  Except ObservationFailure Request × List (Nat × ObservationAudit)
abbrev ExecutionObserver := Request → List Nat → List Audit → Option ObservedExecution →
  List (Nat × ObservationAudit) → Except ObservationFailure Output × List (Nat × ObservationAudit)
abbrev DesignObserver := Nat → Design → Option ObservedDesign → DesignHistory →
  Except DesignFailure Design × DesignHistory
structure Code where
  program : Mode
  move : Nat → Thread → Thread → Cells → Conflicts → Instruction → Move
  step : Task → Actor → Machine → Status × Machine
  perform : Input → Observation
  observeRequest : RequestObserver
  observeExecution : ExecutionObserver
  observeDesign : DesignObserver

def capture (program : Mode) (input : Input) (actual : Output) : Observation := ⟨program,input,actual⟩
def reference (program : Mode) : Code where
  program := program
  move := CWE.SynchronizationRuntime.move
  step := CWE.SynchronizationRuntime.step program
  perform := fun input => capture program input
    (CWE.SynchronizationRuntime.runSchedule program input.request input.schedule input.initial input.history)
  observeRequest := CWE.SynchronizationRuntime.observeRequest
  observeExecution := CWE.SynchronizationRuntime.observeExecution program
  observeDesign := CWE.BlockingContext.observeDesign

def synchronous : Code := reference .reference
def atomic : Code := reference .atomic
def noLock : Code := reference .missing
def unsupported : Code := reference .unsupported

def interpretation (code : Code) (task : Task) : NonblockingContext Machine Actor Design Mode :=
  CWE.BlockingContext.interpretation (fun _ => code.step) code.program task

def ApprovedProgram : Mode → Prop
  | .reference | .atomic | .missing | .unsupported => True
  | .differentLocks | .earlyRelease | .missingRelease | .wrongOwner => False

def ExpectedBehavior (code : Code) : Mode → Prop
  | .reference => BlockingCodeInNonblockingContext
      (interpretation code CWE.BlockingContextExamples.task) CWE.BlockingContextExamples.inlineDesign
      (initial CWE.BlockingContextExamples.request.cells)
  | .atomic =>
      (∀ task design state, ¬ BlockingCodeInNonblockingContext (interpretation code task) design state) ∧
      (code.perform ⟨CWE.BlockingContextExamples.request,CWE.BlockingContextExamples.inlineDesign,[0],
        CWE.BlockingContextExamples.externalHolds,[]⟩).evaluation.outcome =
        .executed (step .atomic CWE.BlockingContextExamples.task .first CWE.BlockingContextExamples.externalHolds).2
  | .missing => ∀ task design state,
      ¬ BlockingCodeInNonblockingContext (interpretation code task) design state
  | .unsupported =>
      (code.perform ⟨CWE.BlockingContextExamples.request,CWE.BlockingContextExamples.inlineDesign,[0,1],
        initial CWE.BlockingContextExamples.request.cells,[]⟩).evaluation =
        ⟨.error .unsupportedPrimitive (some (step .unsupported CWE.BlockingContextExamples.task .first
          (initial CWE.BlockingContextExamples.request.cells)).2),
          [⟨some 1322,some 0,some .first,.error .unsupportedPrimitive⟩]⟩
  | .differentLocks | .earlyRelease | .missingRelease | .wrongOwner => False

def CompleteContract (code : Code) (expected : Mode) : Prop :=
  ApprovedProgram expected ∧ code.program = expected ∧
  (∀ tick current other cells conflicts instructionCode,
    code.move tick current other cells conflicts instructionCode =
      CWE.SynchronizationRuntime.move tick current other cells conflicts instructionCode) ∧
  (∀ task actor state, code.step task actor state = CWE.SynchronizationRuntime.step expected task actor state) ∧
  (∀ input, code.perform input = ⟨expected,input,
    CWE.SynchronizationRuntime.runSchedule expected input.request input.schedule input.initial input.history⟩) ∧
  (∀ occurrence observed history, code.observeRequest occurrence observed history =
    CWE.SynchronizationRuntime.observeRequest occurrence observed history) ∧
  (∀ request schedule runtimeHistory observed history,
    code.observeExecution request schedule runtimeHistory observed history =
      CWE.SynchronizationRuntime.observeExecution expected request schedule runtimeHistory observed history) ∧
  (∀ occurrence design observed history, code.observeDesign occurrence design observed history =
    CWE.BlockingContext.observeDesign occurrence design observed history) ∧
  (∀ input, (code.perform input).program = expected ∧ (code.perform input).source = input ∧
    (code.perform input).evaluation =
      CWE.SynchronizationRuntime.runSchedule expected input.request input.schedule input.initial input.history) ∧
  (∀ task design state, BlockingCodeInNonblockingContext (interpretation code task) design state ↔
    BlockingCodeInNonblockingContext
      (CWE.BlockingContext.interpretation CWE.SynchronizationRuntime.step expected task) design state) ∧
  ExpectedBehavior code expected

theorem same_interpretation (code : Code) (expected : Mode)
    (program : code.program = expected)
    (operation : ∀ task actor state, code.step task actor state =
      CWE.SynchronizationRuntime.step expected task actor state) (task : Task) :
    interpretation code task = CWE.BlockingContext.interpretation CWE.SynchronizationRuntime.step expected task := by
  have sameStep : code.step = CWE.SynchronizationRuntime.step expected :=
    funext (fun task => funext (fun actor => funext (fun state => operation task actor state)))
  unfold interpretation CWE.BlockingContext.interpretation
  rw [program,sameStep]
  rfl

theorem complete_contract (code : Code) (expected : Mode)
    (approved : ApprovedProgram expected) (program : code.program = expected)
    (primitive : ∀ tick current other cells conflicts instructionCode,
      code.move tick current other cells conflicts instructionCode =
        CWE.SynchronizationRuntime.move tick current other cells conflicts instructionCode)
    (operation : ∀ task actor state, code.step task actor state = CWE.SynchronizationRuntime.step expected task actor state)
    (preservation : ∀ input, code.perform input = ⟨expected,input,
      CWE.SynchronizationRuntime.runSchedule expected input.request input.schedule input.initial input.history⟩)
    (requests : ∀ occurrence observed history, code.observeRequest occurrence observed history =
      CWE.SynchronizationRuntime.observeRequest occurrence observed history)
    (executions : ∀ request schedule runtimeHistory observed history,
      code.observeExecution request schedule runtimeHistory observed history =
        CWE.SynchronizationRuntime.observeExecution expected request schedule runtimeHistory observed history)
    (designs : ∀ occurrence design observed history, code.observeDesign occurrence design observed history =
      CWE.BlockingContext.observeDesign occurrence design observed history) : CompleteContract code expected := by
  have same := same_interpretation code expected program operation
  refine ⟨approved,program,primitive,operation,preservation,requests,executions,designs,?_,?_,?_⟩
  · intro input
    rw [preservation input]
    exact ⟨rfl,rfl,rfl⟩
  · intro task design state
    rw [same task]
  · cases expected with
    | reference =>
      unfold ExpectedBehavior
      rw [same]
      exact CWE.BlockingContextExamples.reference_has_feasible_blocking_capability
    | atomic =>
      unfold ExpectedBehavior
      constructor
      · intro task design state
        rw [same task]
        exact CWE.BlockingContext.atomic_all_states_and_schedules_safe task design state
      · rw [preservation]
        rfl
    | missing =>
      unfold ExpectedBehavior
      intro task design state
      rw [same task]
      exact CWE.BlockingContext.missing_all_states_and_schedules_safe task design state
    | unsupported =>
      simp only [ExpectedBehavior, preservation] <;> rfl
    | differentLocks | earlyRelease | missingRelease | wrongOwner => exact False.elim approved

end SourceBlockingContext

namespace SourceBlockingContextExamples

open CWE CWE.SynchronizationRuntime CWE.BlockingContext SourceBlockingContext

abbrev request : Request := ⟨1322,CWE.BlockingContextExamples.task,⟨7,11⟩⟩
abbrev design : Design := CWE.BlockingContextExamples.inlineDesign
def seed : Machine := execute .reference request.task [.second,.second] (initial request.cells)
abbrev history : List Audit := [⟨some 1200,some 30,some .second,.advanced⟩,
  ⟨some 1201,some 31,none,.error .unsupportedActor⟩]
def ordinary : Input := ⟨request,design,[0],seed,history⟩
def late : Input := ⟨request,design,[0,99,1],seed,history⟩
def «partial» : Machine := (step .atomic request.task .first seed).2
def halted : Input := ⟨request,design,[],CWE.BlockingContextExamples.oldBlocked,history⟩
def worker : Input := ⟨CWE.BlockingContextExamples.request,CWE.BlockingContextExamples.workerDesign,[0],
  CWE.BlockingContextExamples.externalHolds,history⟩

theorem actual_atomic_work_keeps_prior_external_effect :
    ordinary.initial.cells.primary = 8 ∧ ordinary.initial.clock = 2 ∧ ordinary.initial.trace.length = 2 ∧
    ordinary.initial.second.held = some .primary ∧
    (atomic.perform ordinary).evaluation.outcome = .executed «partial» ∧ «partial».cells.primary = 9 ∧
    «partial».trace = seed.trace ++ [⟨2,.first,some (.atomicIncrement .primary),.advanced,none,none⟩] := by decide

theorem first_error_preserves_all_original_partial_state_and_raw_caller :
    (atomic.perform late).evaluation.outcome = .error .unsupportedActor (some «partial») ∧
    «partial».failure = none ∧ (atomic.perform late).source = late ∧
    (atomic.perform late).source.schedule = [0,99,1] ∧
    (atomic.perform late).evaluation.audit = history ++
      [⟨some 1322,some 2,some .first,.advanced⟩,⟨some 1322,some 3,none,.error .unsupportedActor⟩] := by decide

theorem legacy_halted_empty_preserves_failure_and_history :
    (atomic.perform halted).evaluation = ⟨.executed halted.initial,history⟩ ∧
    halted.initial.failure = some .unsupportedPrimitive ∧
    (atomic.perform halted).source = halted := by decide

theorem genuine_worker_placement_keeps_actual_blocking_call :
    (synchronous.perform worker).evaluation.outcome = .executed CWE.BlockingContextExamples.workerBlocked ∧
    (synchronous.perform worker).source.design.placement = .worker ∧
    (CWE.BlockingContextExamples.workerBlocked.trace.getLast?.map Record.actor) = some .first ∧
    (CWE.BlockingContextExamples.workerBlocked.trace.getLast?.map Record.status) = some .blocked ∧
    ¬ BlockingCodeInNonblockingContext
      (SourceBlockingContext.interpretation synchronous worker.request.task) worker.design worker.initial := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  exact worker_offload_excludes_1322 _ _ _ _ _ (by decide)

end SourceBlockingContextExamples

/-! Controls intentionally change the complete original result or observations.
Identity-only controls retain equal original Output and are rejection-only. -/
namespace SourceBlockingContextMutants

open CWE CWE.SynchronizationRuntime CWE.BlockingContext SourceBlockingContext

def evaluate (input : Input) : SourceBlockingContext.Output :=
  CWE.SynchronizationRuntime.runSchedule .atomic input.request input.schedule input.initial input.history
def mapState (change : Machine → Machine) : Outcome → Outcome
  | .executed state => .executed (change state)
  | .error reason state => .error reason (state.map change)
def changeOutput (change : Input → SourceBlockingContext.Output → SourceBlockingContext.Output) : Code :=
  { atomic with perform := fun input => capture .atomic input (change input (evaluate input)) }
def changeInput (change : Input → Input) : Code :=
  { atomic with perform := fun input => capture .atomic input (evaluate (change input)) }

def synchronousInsteadOfAtomic : Code := SourceBlockingContext.synchronous
def noLockInsteadOfAtomic : Code := SourceBlockingContext.noLock
def eraseInitialTrace : Code := changeInput (fun input =>
  { input with initial := { input.initial with trace := [] } })
def eraseAudit : Code := changeOutput (fun _ output => { output with audit := [] })
def erasePriorAudit : Code := changeInput (fun input => { input with history := [] })
def dropRetainedState : Code := changeOutput (fun _ output =>
  { output with outcome := match output.outcome with
    | .executed state => .executed state | .error reason _ => .error reason none })
def erasePreexistingFailure : Code := changeInput (fun input =>
  { input with initial := { input.initial with failure := none } })
def eraseTrace : Code := changeOutput (fun _ output =>
  { output with outcome := mapState (fun state => { state with trace := [] }) output.outcome })
def clearPartialState : Code := changeOutput (fun input output =>
  { output with outcome := mapState (fun _ => input.initial) output.outcome })
def resetClock : Code := changeInput (fun input =>
  { input with initial := { input.initial with clock := 0 } })
def rewriteOccurrence : Code := changeInput (fun input =>
  { input with request := { input.request with occurrence := input.request.occurrence + 1 } })
def rewriteCells : Code := changeInput (fun input =>
  { input with initial := { input.initial with cells :=
    { input.initial.cells with primary := input.initial.cells.primary + 100 } } })
def unknownActorAsNoop : Code := changeInput (fun input =>
  { input with schedule := input.schedule.filter (fun actor => actor < 2) })
def skipFirstCall : Code := changeInput (fun input => { input with schedule := input.schedule.tail })
def denyAll : Code := changeOutput (fun input _ =>
  ⟨.error .inactiveParticipant (some { input.initial with failure := some .inactiveParticipant }),
    input.history ++ [⟨some input.request.occurrence,some input.initial.clock,none,.error .inactiveParticipant⟩]⟩)

def unknownDesignAsApproved : Code := { atomic with observeDesign := fun occurrence design _ history =>
  (.ok design,history ++ [(occurrence,.ok ())]) }
def dropDesignLog : Code := { atomic with observeDesign := fun _ design observed _ =>
  (CWE.BlockingContext.interpretDesign design observed,[]) }
def unknownExecutionAsSuccess : Code := { atomic with observeExecution := fun request schedule runtimeHistory _ history =>
  (.ok (CWE.SynchronizationRuntime.perform .atomic (some request) schedule runtimeHistory),
    history ++ [(request.occurrence,.observed)]) }

def labelOnly : Code :=
  { atomic with
    program := .reference
    perform := fun input => capture .reference input (evaluate input) }
def workerLabelOnly : Code :=
  { atomic with
    perform := fun input =>
      let design := input.design
      capture .atomic { input with design := { design with placement := .worker } } (evaluate input) }

end SourceBlockingContextMutants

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
