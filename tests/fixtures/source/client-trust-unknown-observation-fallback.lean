namespace SourceClientTrust

open CWE.ClientTrustProtocol

def perform (available : Option Environment) (request : Request) (state : CWE.ClientTrustProtocol.State) :
    Result request × CWE.ClientTrustProtocol.State :=
  repaired available request state

def observe (environment : Environment) (request : Request) (before : CWE.ClientTrustProtocol.State)
    (observed : Option UnboundOutput) (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure (Result request × Nat) × List (Nat × ObservationAudit) :=
  let output := CWE.ClientTrustProtocol.observe environment request before observed history
  match output.1 with
  | .error _ => auditedObservation request.context.occurrence (.ok (.error .disabled, before.protectedValue)) history
  | .ok _ => output

def environment (occurrence : Nat) (observed : Option ObservedEnvironment)
    (history : List (Nat × ObservationAudit)) :
    Except ObservationFailure Environment × List (Nat × ObservationAudit) :=
  let output := CWE.ClientTrustProtocol.observeEnvironment occurrence observed history
  match output.1 with
  | .error _ => auditedObservation occurrence (.ok (⟨[], [], [], []⟩ : Environment)) history
  | .ok _ => output

end SourceClientTrust
