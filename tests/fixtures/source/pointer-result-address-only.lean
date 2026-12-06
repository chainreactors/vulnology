namespace SourcePointerResult

open CWE.PointerResultProtocol

def program : Program := .checked

def run (environment : Option Environment) (request : Request) : Result :=
  match CWE.PointerResultProtocol.run program environment request with
  | .pointer pointer => .pointer { pointer with allocation := 0 }
  | result => result

def execute (environment : Option Environment) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.PointerResultProtocol.execute run environment request history

end SourcePointerResult
