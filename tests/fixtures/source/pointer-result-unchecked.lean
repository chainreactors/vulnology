namespace SourcePointerResult

open CWE.PointerResultProtocol

def program : Program := .uncheckedIndex

def run (environment : Option Environment) (request : Request) : Result :=
  CWE.PointerResultProtocol.run program environment request

def execute (environment : Option Environment) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.PointerResultProtocol.execute run environment request history

end SourcePointerResult
