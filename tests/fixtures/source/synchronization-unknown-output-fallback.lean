namespace SourceSynchronization

open CWE.SynchronizationRuntime

def step (task : CWE.SynchronizationRuntime.Task) (actor : Actor) (state : Machine) : Status × Machine :=
  CWE.SynchronizationRuntime.step .reference task actor state

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  CWE.SynchronizationRuntime.perform .reference available schedule history

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  CWE.SynchronizationRuntime.observeRequest occurrence observed history

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Output × List (Nat × ObservationAudit) :=
  match observed with
  | none => CWE.SynchronizationRuntime.audited request.occurrence
      (.ok (CWE.SynchronizationRuntime.perform .reference (some request) schedule runtimeHistory)) history
  | some _ => CWE.SynchronizationRuntime.observeExecution .reference request schedule runtimeHistory observed history

end SourceSynchronization
