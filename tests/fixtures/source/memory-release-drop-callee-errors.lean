namespace SourceMemoryReleaseUnsafe
open CWE.MemoryReleaseProtocol

def allocate (environment : Environment) (state : CWE.MemoryReleaseProtocol.State)
    (allocator : Nat) (request : CWE.TypedResourceProtocol.OriginRequest) : CWE.MemoryReleaseProtocol.State × Result :=
  CWE.MemoryReleaseProtocol.allocate environment state allocator request

def initializeResource (environment : Environment) (state : CWE.MemoryReleaseProtocol.State)
    (storage : AutomaticStorage) (allocator : Nat) (request : CWE.TypedResourceProtocol.OriginRequest) : CWE.MemoryReleaseProtocol.State × Result :=
  CWE.MemoryReleaseProtocol.initializeResource environment state storage allocator request

def release (environment : Environment) (state : CWE.MemoryReleaseProtocol.State) (request : Request) : CWE.MemoryReleaseProtocol.State × Result :=
  let result := CWE.MemoryReleaseProtocol.uncheckedRelease environment state request
  match result.2 with
  | .invoked call => match call.outcome with
    | .returnedError _ => ({ result.1 with audit := state.audit }, result.2)
    | _ => result
  | _ => result

def observeOutcome {mode environment} (context : CallContext mode environment)
    (observed : Option Outcome) (history : List Failure) : Except Failure Outcome × List Failure :=
  context.observeOutcome observed history

end SourceMemoryReleaseUnsafe
