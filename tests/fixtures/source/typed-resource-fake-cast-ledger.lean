namespace SourceTypedResource
open CWE.TypedResourceProtocol

def cast (environment : Environment) (state : CWE.TypedResourceProtocol.State) (request : CastRequest) : CWE.TypedResourceProtocol.State × Result :=
  CWE.TypedResourceProtocol.cast environment state request

def access (environment : Environment) (state : CWE.TypedResourceProtocol.State) (request : AccessRequest) : CWE.TypedResourceProtocol.State × Result :=
  let converted : CastExecution := ⟨request.pointer.cast.getD 0,
    ⟨request.pointer.lifetime, request.pointer.address, request.pointer.view.type,
      request.pointer.view.layout.getD 1, [], 0, .allocation, true⟩,
    ⟨request.pointer, request.pointer.view, .use request.command⟩, request.pointer⟩
  CWE.TypedResourceProtocol.access environment { state with events := state.events ++ [.cast converted] } request

def observePointer (observed : Option ObservedPointer) (history : List Failure) : Except Failure Pointer × List Failure :=
  CWE.TypedResourceProtocol.observePointer observed history

def observeOutcome {program environment} (context : AccessContext program environment)
    (observed : Option ReadOutcome) (history : List Failure) : Except Failure ReadOutcome × List Failure :=
  context.observeOutcome observed history

end SourceTypedResource
