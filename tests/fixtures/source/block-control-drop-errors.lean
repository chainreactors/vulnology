namespace SourceBlockControlDropErrors

open CWE.BlockControlProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parsed : Except Failure Parsed := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.BlockControlProtocol.evaluate program request

def run (request : Request) : Output :=
  let output := CWE.BlockControlProtocol.present reporting (evaluate request)
  match output.result with
  | .error _ => { output with result := .returned 0 }
  | _ => output

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.BlockControlProtocol.execute run request history

end SourceBlockControlDropErrors
