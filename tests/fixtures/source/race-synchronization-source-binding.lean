/-! Thin identity capture over one complete existing SourceSynchronization
file. SourceRaceProgram.program is a fixed per-source declaration, not a runtime
mode selector. Each source mapping must prove all four original functions equal
the same program's functions; the declaration alone establishes no semantics. -/
namespace SourceRaceSynchronization

open CWE.SynchronizationRuntime

structure StepCaller where
  task : Task
  actor : Actor
  state : Machine
  deriving DecidableEq

structure RunCaller where
  available : Option Request
  schedule : List Nat
  history : List Audit
  deriving DecidableEq

structure RequestCaller where
  occurrence : Nat
  observed : Option ObservedRequest
  history : List (Nat × ObservationAudit)
  deriving DecidableEq

structure ExecutionCaller where
  request : Request
  schedule : List Nat
  runtimeHistory : List Audit
  observed : Option ObservedExecution
  history : List (Nat × ObservationAudit)
  deriving DecidableEq

structure Bound (Caller Result : Type) where
  program : Mode
  caller : Caller
  result : Result
  deriving DecidableEq

/-- Each original operation is called exactly once. Capture only associates the
original complete caller with that returned value; no runtime is replayed here. -/
def step (task : Task) (actor : Actor) (state : Machine) : Bound StepCaller (Status × Machine) :=
  let result := SourceSynchronization.step task actor state
  ⟨SourceRaceProgram.program,⟨task,actor,state⟩,result⟩

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Bound RunCaller Output :=
  let result := SourceSynchronization.perform available schedule history
  ⟨SourceRaceProgram.program,⟨available,schedule,history⟩,result⟩

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Bound RequestCaller (Except ObservationFailure Request × List (Nat × ObservationAudit)) :=
  let result := SourceSynchronization.observeRequest occurrence observed history
  ⟨SourceRaceProgram.program,⟨occurrence,observed,history⟩,result⟩

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Bound ExecutionCaller (Except ObservationFailure Output × List (Nat × ObservationAudit)) :=
  let result := SourceSynchronization.observeExecution request schedule runtimeHistory observed history
  ⟨SourceRaceProgram.program,⟨request,schedule,runtimeHistory,observed,history⟩,result⟩

end SourceRaceSynchronization
