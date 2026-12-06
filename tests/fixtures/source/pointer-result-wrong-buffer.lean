namespace SourcePointerResult

open CWE.PointerResultProtocol

def program : Program := .checked

def run (environment : Option Environment) (request : Request) : Result :=
  CWE.PointerResultProtocol.run program (environment.map (fun snapshot => { snapshot with expected := { snapshot.expected with start := 0, extent := 20 } })) request

def execute (environment : Option Environment) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.PointerResultProtocol.execute run environment request history

end SourcePointerResult
