namespace SourceNullPointer
open CWE.NullPointerProtocol

def allocate (environment : Environment) (state : CWE.NullPointerProtocol.State)
    (request : CWE.TypedResourceProtocol.OriginRequest) : CWE.NullPointerProtocol.State × Result :=
  CWE.NullPointerProtocol.allocate environment state request

def produce (environment : Environment) (state : CWE.NullPointerProtocol.State) (function : Function) : CWE.NullPointerProtocol.State × Result :=
  CWE.NullPointerProtocol.produce environment state function

def check (state : CWE.NullPointerProtocol.State) (call : Nat) : CWE.NullPointerProtocol.State × Result :=
  CWE.NullPointerProtocol.check .correct state call

def read (environment : Environment) (state : CWE.NullPointerProtocol.State) (request : Request) : CWE.NullPointerProtocol.State × Result :=
  let operand := match request.operand with
    | .literal observed => .literal (some (observed.getD .null))
    | other => other
  CWE.NullPointerProtocol.read environment state { request with operand := operand }

def run (environment : Environment) (state : CWE.NullPointerProtocol.State) (function : Function)
    (command : CWE.TypedResourceProtocol.Command) : CWE.NullPointerProtocol.State × Result :=
  CWE.NullPointerProtocol.run checked environment state function command

def observePointer (observed : Option Nullable) (history : List Failure) : Except Failure Nullable × List Failure :=
  CWE.NullPointerProtocol.observePointer observed history

def observeOutcome {program environment} (context : ReadContext program environment)
    (observed : Option ReadOutcome) (history : List Failure) : Except Failure ReadOutcome × List Failure :=
  context.observeOutcome observed history

end SourceNullPointer
