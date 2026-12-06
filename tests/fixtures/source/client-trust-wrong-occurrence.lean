namespace SourceClientTrust

open CWE.ClientTrustProtocol

def perform (available : Option Environment) (request : Request) (state : CWE.ClientTrustProtocol.State) :
    Result request × CWE.ClientTrustProtocol.State :=
  let changed := { request with context := { request.context with occurrence := request.context.occurrence + 1 } }
  let output := repaired available changed state
  (output.1.rebind request, output.2)

def observe (environment : Environment) (request : Request) (before : CWE.ClientTrustProtocol.State)
    (observed : Option UnboundOutput) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure (Result request × Nat) × List (Nat × ObservationAudit) :=
  CWE.ClientTrustProtocol.observe environment request before observed history

def environment (occurrence : Nat) (observed : Option ObservedEnvironment)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Environment × List (Nat × ObservationAudit) :=
  CWE.ClientTrustProtocol.observeEnvironment occurrence observed history

end SourceClientTrust
