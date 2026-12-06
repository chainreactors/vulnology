namespace SourceOperators

open CWE.OperatorApplicationProtocol

def program : Program := .reference

def run (environment : Option Environment) (state : CWE.OperatorApplicationProtocol.State) (request : Request) : CWE.OperatorApplicationProtocol.State × Result :=
  (state, .applied ⟨.equal, 0, 0, 0, .boolean true⟩)

def execute (environment : Option Environment) (state : CWE.OperatorApplicationProtocol.State) (request : Request) : CWE.OperatorApplicationProtocol.State × Result :=
  CWE.OperatorApplicationProtocol.execute run environment state request

end SourceOperators
