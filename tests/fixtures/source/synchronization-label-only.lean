namespace SourceSynchronization

open CWE.SynchronizationRuntime

def step (task : CWE.SynchronizationRuntime.Task) (actor : Actor) (state : Machine) : Status × Machine :=
  let output := CWE.SynchronizationRuntime.step .reference task actor state
  (output.1, { output.2 with cells := state.cells })

def perform (available : Option Request) (schedule : List Nat) (history : List Audit) : Output :=
  let output := CWE.SynchronizationRuntime.perform .reference available schedule history
  match available, output.outcome with
  | some request, .executed state => { output with outcome := .executed { state with cells := request.cells } }
  | _, _ => output

def observeRequest (occurrence : Nat) (observed : Option ObservedRequest)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Request × List (Nat × ObservationAudit) :=
  CWE.SynchronizationRuntime.observeRequest occurrence observed history

def observeExecution (request : Request) (schedule : List Nat) (runtimeHistory : List Audit)
    (observed : Option ObservedExecution) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Output × List (Nat × ObservationAudit) :=
  CWE.SynchronizationRuntime.observeExecution .reference request schedule runtimeHistory observed history

end SourceSynchronization
