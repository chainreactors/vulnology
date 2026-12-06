namespace SourceBlockControlWrongBranch

open CWE.BlockControlProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parsed : Except Failure Parsed := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.BlockControlProtocol.evaluate program { request with guard := request.guard.map (fun value => !value) }

def run (request : Request) : Output :=
  CWE.BlockControlProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.BlockControlProtocol.execute run request history

end SourceBlockControlWrongBranch
