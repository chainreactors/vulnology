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
