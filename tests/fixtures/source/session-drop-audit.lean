namespace SourceSession

open CWE CWE.SessionProtocol

/-- These entry points call the shared verified session machine directly. -/
def create (state : SessionProtocol.State) (request : Login) : SessionProtocol.State :=
  SessionProtocol.establish state request

def handle (state : SessionProtocol.State) (request : Action) : SessionProtocol.State :=
  let result := SessionProtocol.handle state request
  { result with audit := state.audit }

def observe (expected : Nat) (observed : Option ObservedState) (history : List (Nat × ObservationFailure)) :
    Except ObservationFailure SessionProtocol.State × List (Nat × ObservationFailure) :=
  SessionProtocol.observe expected observed history

end SourceSession
