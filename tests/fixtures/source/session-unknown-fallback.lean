namespace SourceSession

open CWE CWE.SessionProtocol

/-- These entry points call the shared verified session machine directly. -/
def create (state : SessionProtocol.State) (request : Login) : SessionProtocol.State :=
  SessionProtocol.establish state request

def handle (state : SessionProtocol.State) (request : Action) : SessionProtocol.State :=
  SessionProtocol.handle state request

def observe (expected : Nat) (observed : Option ObservedState) (history : List (Nat × ObservationFailure)) :
    Except ObservationFailure SessionProtocol.State × List (Nat × ObservationFailure) :=
  match SessionProtocol.observe expected observed history with
  | (.error _, _) => (.ok SessionProtocol.initial, history)
  | result@(.ok _, _) => result

end SourceSession
