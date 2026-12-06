namespace SourceInitializationUnsafe
open CWE.InitializationProtocol

def create (environment : Environment) (state : CWE.InitializationProtocol.State) (request : CreateRequest) : CWE.InitializationProtocol.State × Result :=
  CWE.InitializationProtocol.create environment state request

def store (environment : Environment) (state : CWE.InitializationProtocol.State) (request : StoreRequest) : CWE.InitializationProtocol.State × Result :=
  CWE.InitializationProtocol.store environment state request

def initializeResource (environment : Environment) (state : CWE.InitializationProtocol.State) (request : InitializerRequest) : CWE.InitializationProtocol.State × Result :=
  CWE.InitializationProtocol.uncheckedInitialize environment state request

def read (environment : Environment) (state : CWE.InitializationProtocol.State) (request : CWE.TypedResourceProtocol.AccessRequest) : CWE.InitializationProtocol.State × Result :=
  let result := CWE.InitializationProtocol.uncheckedRead environment state request
  match result.2 with
  | .used use => match use.outcome with
    | .undefined => ({ result.1 with heap := state.heap }, result.2)
    | _ => result
  | _ => result

def run (environment : Environment) (state : CWE.InitializationProtocol.State) (request : CallerRequest) : CWE.InitializationProtocol.State × Result :=
  CWE.InitializationProtocol.run unchecked environment state request

def knowledge (environment : Environment) (state : CWE.InitializationProtocol.State) (target : Target) : Option CWE.InitializationState :=
  CWE.InitializationProtocol.knowledge environment state target

def approved (environment : Environment) (state : CWE.InitializationProtocol.State) (target : Target) : Except Failure Bool :=
  CWE.InitializationProtocol.approved environment state target

def observeState {program environment} (snapshot : Snapshot program environment) (target : Target)
    (observed : Option CWE.InitializationState) (history : List Failure) : Except Failure CWE.InitializationState × List Failure :=
  snapshot.observeState target observed history

end SourceInitializationUnsafe
