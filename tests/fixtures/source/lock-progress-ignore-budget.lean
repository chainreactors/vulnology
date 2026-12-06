namespace SourceLockProgress

open CWE.LockProgressRuntime

def step (request : Request) (actor : Actor) (state : Machine) : Status × Machine :=
  CWE.LockProgressRuntime.step .ordered request actor state

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  CWE.LockProgressRuntime.perform .ordered available schedule history

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  let output := CWE.LockProgressRuntime.observeRequest occurrence observed history
  (output.1.map (fun request => { request with allowance := CWE.LockProgressRuntime.onceAllowance }), output.2)

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Output × List (Nat × ObservationAudit) :=
  CWE.LockProgressRuntime.observeExecution .ordered request schedule runtimeHistory observed history

end SourceLockProgress
