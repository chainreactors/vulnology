namespace SourceClientTrust

open CWE.ClientTrustProtocol

def perform (available : Option Environment) (request : Request) (state : CWE.ClientTrustProtocol.State) :
    Result request × CWE.ClientTrustProtocol.State :=
  let output := repaired available request state
  match output.1 with
  | .error reason => (.denied ⟨none, false, ⟨none, none⟩, none, none⟩ reason, output.2)
  | .executed _ _ | .denied _ _ => output

def observe (environment : Environment) (request : Request) (before : CWE.ClientTrustProtocol.State)
    (observed : Option UnboundOutput) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure (Result request × Nat) × List (Nat × ObservationAudit) :=
  CWE.ClientTrustProtocol.observe environment request before observed history

def environment (occurrence : Nat) (observed : Option ObservedEnvironment)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Environment × List (Nat × ObservationAudit) :=
  CWE.ClientTrustProtocol.observeEnvironment occurrence observed history

end SourceClientTrust
