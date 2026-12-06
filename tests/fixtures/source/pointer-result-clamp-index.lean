namespace SourcePointerResult

open CWE.PointerResultProtocol

def program : Program := .checked

def run (environment : Option Environment) (request : Request) : Result :=
  CWE.PointerResultProtocol.run program environment { request with index := request.index.map (fun index => max index 0) }

def execute (environment : Option Environment) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.PointerResultProtocol.execute run environment request history

end SourcePointerResult
