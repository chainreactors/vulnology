namespace SourceOperators

open CWE.OperatorApplicationProtocol

def program : Program := .reference

def run (environment : Option Environment) (state : CWE.OperatorApplicationProtocol.State) (request : Request) : CWE.OperatorApplicationProtocol.State × Result :=
  let result := CWE.OperatorApplicationProtocol.run program environment state request
  match result.2 with
  | .error _ => (result.1, .returned false)
  | _ => result

def execute (environment : Option Environment) (state : CWE.OperatorApplicationProtocol.State) (request : Request) : CWE.OperatorApplicationProtocol.State × Result :=
  CWE.OperatorApplicationProtocol.execute run environment state request

end SourceOperators
