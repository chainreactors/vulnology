namespace SourceNullPointerUnsafe
open CWE.NullPointerProtocol

def allocate (environment : Environment) (state : CWE.NullPointerProtocol.State)
    (request : CWE.TypedResourceProtocol.OriginRequest) : CWE.NullPointerProtocol.State × Result :=
  CWE.NullPointerProtocol.allocate environment state request

def produce (environment : Environment) (state : CWE.NullPointerProtocol.State) (function : Function) : CWE.NullPointerProtocol.State × Result :=
  CWE.NullPointerProtocol.produce environment state function

def check (state : CWE.NullPointerProtocol.State) (call : Nat) : CWE.NullPointerProtocol.State × Result :=
  CWE.NullPointerProtocol.check .correct state call

def read (environment : Environment) (state : CWE.NullPointerProtocol.State) (request : Request) : CWE.NullPointerProtocol.State × Result :=
  let result := CWE.NullPointerProtocol.uncheckedRead environment state request
  match result.2 with
  | .read execution => match execution.outcome with
    | .nullFault => ({ result.1 with audit := state.audit }, result.2)
    | _ => result
  | _ => result

def run (environment : Environment) (state : CWE.NullPointerProtocol.State) (function : Function)
    (command : CWE.TypedResourceProtocol.Command) : CWE.NullPointerProtocol.State × Result :=
  CWE.NullPointerProtocol.run unchecked environment state function command

def observePointer (observed : Option Nullable) (history : List Failure) : Except Failure Nullable × List Failure :=
  CWE.NullPointerProtocol.observePointer observed history

def observeOutcome {program environment} (context : ReadContext program environment)
    (observed : Option ReadOutcome) (history : List Failure) : Except Failure ReadOutcome × List Failure :=
  context.observeOutcome observed history

end SourceNullPointerUnsafe
