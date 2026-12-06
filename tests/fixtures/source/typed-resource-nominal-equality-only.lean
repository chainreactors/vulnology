namespace SourceTypedResource
open CWE.TypedResourceProtocol

def cast (environment : Environment) (state : CWE.TypedResourceProtocol.State) (request : CastRequest) : CWE.TypedResourceProtocol.State × Result :=
  CWE.TypedResourceProtocol.cast environment state request

def access (environment : Environment) (state : CWE.TypedResourceProtocol.State) (request : AccessRequest) : CWE.TypedResourceProtocol.State × Result :=
  match resolve state request.pointer with
  | .ok resource => if resource.type = request.pointer.view.type then
      CWE.TypedResourceProtocol.uncheckedAccess environment state request
    else CWE.TypedResourceProtocol.access environment state request
  | .error _ => CWE.TypedResourceProtocol.access environment state request

def observePointer (observed : Option ObservedPointer) (history : List Failure) : Except Failure Pointer × List Failure :=
  CWE.TypedResourceProtocol.observePointer observed history

def observeOutcome {program environment} (context : AccessContext program environment)
    (observed : Option ReadOutcome) (history : List Failure) : Except Failure ReadOutcome × List Failure :=
  context.observeOutcome observed history

end SourceTypedResource
