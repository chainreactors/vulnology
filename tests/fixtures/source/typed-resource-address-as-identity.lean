namespace SourceTypedResource
open CWE.TypedResourceProtocol

def cast (environment : Environment) (state : CWE.TypedResourceProtocol.State) (request : CastRequest) : CWE.TypedResourceProtocol.State × Result :=
  CWE.TypedResourceProtocol.cast environment state request

def access (environment : Environment) (state : CWE.TypedResourceProtocol.State) (request : AccessRequest) : CWE.TypedResourceProtocol.State × Result :=
  let pointer := match lookupAddress state.resources request.pointer.address with
    | none => request.pointer
    | some resource => { request.pointer with lifetime := resource.lifetime }
  CWE.TypedResourceProtocol.access environment state { request with pointer := pointer }

def observePointer (observed : Option ObservedPointer) (history : List Failure) : Except Failure Pointer × List Failure :=
  CWE.TypedResourceProtocol.observePointer observed history

def observeOutcome {program environment} (context : AccessContext program environment)
    (observed : Option ReadOutcome) (history : List Failure) : Except Failure ReadOutcome × List Failure :=
  context.observeOutcome observed history

end SourceTypedResource
