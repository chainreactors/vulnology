namespace SourceMemoryRelease
open CWE.MemoryReleaseProtocol

def allocate (environment : Environment) (state : CWE.MemoryReleaseProtocol.State)
    (allocator : Nat) (request : CWE.TypedResourceProtocol.OriginRequest) : CWE.MemoryReleaseProtocol.State × Result :=
  CWE.MemoryReleaseProtocol.allocate environment state allocator request

def initializeResource (environment : Environment) (state : CWE.MemoryReleaseProtocol.State)
    (storage : AutomaticStorage) (allocator : Nat) (request : CWE.TypedResourceProtocol.OriginRequest) : CWE.MemoryReleaseProtocol.State × Result :=
  CWE.MemoryReleaseProtocol.initializeResource environment state storage allocator request

def release (environment : Environment) (state : CWE.MemoryReleaseProtocol.State) (request : Request) : CWE.MemoryReleaseProtocol.State × Result :=
  let pointer := request.pointer.map fun target => match target with
    | .null => .null
    | .reference base offset => match CWE.TypedResourceProtocol.lookupAddress state.heap.resources base.address with
      | none => target
      | some resource => .reference { base with lifetime := resource.lifetime } offset
  CWE.MemoryReleaseProtocol.release environment state { request with pointer := pointer }

def observeOutcome {mode environment} (context : CallContext mode environment)
    (observed : Option Outcome) (history : List Failure) : Except Failure Outcome × List Failure :=
  context.observeOutcome observed history

end SourceMemoryRelease
