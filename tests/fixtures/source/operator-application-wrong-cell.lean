namespace SourceOperators

open CWE.OperatorApplicationProtocol

def program : Program := .reference

def run (environment : Option Environment) (state : CWE.OperatorApplicationProtocol.State) (request : Request) : CWE.OperatorApplicationProtocol.State × Result :=
  CWE.OperatorApplicationProtocol.run program environment { state with cell := state.cell + 1 } request

def execute (environment : Option Environment) (state : CWE.OperatorApplicationProtocol.State) (request : Request) : CWE.OperatorApplicationProtocol.State × Result :=
  CWE.OperatorApplicationProtocol.execute run environment state request

end SourceOperators
