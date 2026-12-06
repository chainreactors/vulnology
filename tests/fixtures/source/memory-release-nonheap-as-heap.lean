namespace SourceMemoryRelease
open CWE.MemoryReleaseProtocol

def allocate (environment : Environment) (state : CWE.MemoryReleaseProtocol.State)
    (allocator : Nat) (request : CWE.TypedResourceProtocol.OriginRequest) : CWE.MemoryReleaseProtocol.State × Result :=
  CWE.MemoryReleaseProtocol.allocate environment state allocator request

def initializeResource (environment : Environment) (state : CWE.MemoryReleaseProtocol.State)
    (storage : AutomaticStorage) (allocator : Nat) (request : CWE.TypedResourceProtocol.OriginRequest) : CWE.MemoryReleaseProtocol.State × Result :=
  let result := CWE.MemoryReleaseProtocol.initializeResource environment state storage allocator request
  ({ result.1 with origins := result.1.origins.map fun original => { original with storage := .heap } }, result.2)

def release (environment : Environment) (state : CWE.MemoryReleaseProtocol.State) (request : Request) : CWE.MemoryReleaseProtocol.State × Result :=
  CWE.MemoryReleaseProtocol.release environment state request

def observeOutcome {mode environment} (context : CallContext mode environment)
    (observed : Option Outcome) (history : List Failure) : Except Failure Outcome × List Failure :=
  context.observeOutcome observed history

end SourceMemoryRelease
