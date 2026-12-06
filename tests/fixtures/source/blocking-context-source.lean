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
