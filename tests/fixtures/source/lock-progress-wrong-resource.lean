namespace SourceLockProgress

open CWE.LockProgressRuntime

def step (request : Request) (actor : Actor) (state : Machine) : Status × Machine :=
  CWE.LockProgressRuntime.step .ordered request actor state

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  let output := CWE.LockProgressRuntime.perform .ordered available schedule history
  match output.outcome with
  | .executed state =>
      let updated := { state with primaryMutex := state.secondaryMutex, secondaryMutex := state.primaryMutex }
      { output with outcome := .executed updated }
  | .error _ _ => output

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  CWE.LockProgressRuntime.observeRequest occurrence observed history

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Output × List (Nat × ObservationAudit) :=
  CWE.LockProgressRuntime.observeExecution .ordered request schedule runtimeHistory observed history

end SourceLockProgress
