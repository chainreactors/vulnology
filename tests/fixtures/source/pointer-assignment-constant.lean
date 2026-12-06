namespace SourcePointerAssignment

open CWE.PointerAssignmentProtocol

def program : Program := .constant 4096

def apply (environment : Option Environment) (state : CWE.PointerAssignmentProtocol.State) (request : Request) : CWE.PointerAssignmentProtocol.State × Result :=
  CWE.PointerAssignmentProtocol.apply program environment state request

def execute (environment : Option Environment) (state : CWE.PointerAssignmentProtocol.State) (request : Request) : CWE.PointerAssignmentProtocol.State × Result :=
  CWE.PointerAssignmentProtocol.execute program apply environment state request

end SourcePointerAssignment
