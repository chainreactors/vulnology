namespace SourceBlockControlSkipErrorAudit

open CWE.BlockControlProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parsed : Except Failure Parsed := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.BlockControlProtocol.evaluate program request

def run (request : Request) : Output :=
  CWE.BlockControlProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  let actual := CWE.BlockControlProtocol.execute run request history
  match actual.1.result with
  | .error _ => (actual.1, history)
  | _ => actual

end SourceBlockControlSkipErrorAudit
