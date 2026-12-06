namespace SourceLockProgress

open CWE.LockProgressRuntime

def step (request : Request) (actor : Actor) (state : Machine) : Status × Machine :=
  let output := CWE.LockProgressRuntime.step .poolDoubleRelease request actor state
  (output.1, { output.2 with trace := output.2.trace.map (fun record => { record with anomaly := none }) })

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  let output := CWE.LockProgressRuntime.perform .poolDoubleRelease available schedule history
  { output with audit := output.audit.map (fun entry => { entry with anomaly := none }) }

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  CWE.LockProgressRuntime.observeRequest occurrence observed history

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Output × List (Nat × ObservationAudit) :=
  CWE.LockProgressRuntime.observeExecution .poolDoubleRelease request schedule runtimeHistory observed history

end SourceLockProgress
