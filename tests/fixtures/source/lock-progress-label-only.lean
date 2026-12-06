namespace SourceLockProgress

open CWE.LockProgressRuntime

def step (request : Request) (actor : Actor) (state : Machine) : Status × Machine :=
  let output := CWE.LockProgressRuntime.step .ordered request actor state
  (output.1, { output.2 with
    primaryMutex := { output.2.primaryMutex with cells := state.primaryMutex.cells }
    secondaryMutex := { output.2.secondaryMutex with cells := state.secondaryMutex.cells } })

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  let output := CWE.LockProgressRuntime.perform .ordered available schedule history
  match available, output.outcome with
  | some request, .executed state =>
      let updated := { state with
        primaryMutex := { state.primaryMutex with cells := request.cells }
        secondaryMutex := { state.secondaryMutex with cells := request.cells } }
      { output with outcome := .executed updated }
  | _, _ => output

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  CWE.LockProgressRuntime.observeRequest occurrence observed history

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Output × List (Nat × ObservationAudit) :=
  CWE.LockProgressRuntime.observeExecution .ordered request schedule runtimeHistory observed history

end SourceLockProgress
