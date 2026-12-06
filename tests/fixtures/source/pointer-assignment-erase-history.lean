namespace SourcePointerAssignment

open CWE.PointerAssignmentProtocol

def program : Program := .resolve

def apply (environment : Option Environment) (state : CWE.PointerAssignmentProtocol.State) (request : Request) : CWE.PointerAssignmentProtocol.State × Result :=
  CWE.PointerAssignmentProtocol.apply program environment state request

def execute (environment : Option Environment) (state : CWE.PointerAssignmentProtocol.State) (request : Request) : CWE.PointerAssignmentProtocol.State × Result :=
  CWE.PointerAssignmentProtocol.execute program apply environment { state with audit := [] } request

end SourcePointerAssignment
