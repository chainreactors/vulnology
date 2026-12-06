namespace SourceTypedResource
open CWE.TypedResourceProtocol

def cast (environment : Environment) (state : CWE.TypedResourceProtocol.State) (request : CastRequest) : CWE.TypedResourceProtocol.State × Result :=
  CWE.TypedResourceProtocol.cast environment state request

def access (environment : Environment) (state : CWE.TypedResourceProtocol.State) (request : AccessRequest) : CWE.TypedResourceProtocol.State × Result :=
  let result := CWE.TypedResourceProtocol.access environment state request
  match result.2 with
  | .error _ => ({ result.1 with audit := state.audit }, result.2)
  | _ => result

def observePointer (observed : Option ObservedPointer) (history : List Failure) : Except Failure Pointer × List Failure :=
  CWE.TypedResourceProtocol.observePointer observed history

def observeOutcome {program environment} (context : AccessContext program environment)
    (observed : Option ReadOutcome) (history : List Failure) : Except Failure ReadOutcome × List Failure :=
  context.observeOutcome observed history

end SourceTypedResource
