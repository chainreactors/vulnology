namespace SourceBlockControlForgeState

open CWE.BlockControlProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parsed : Except Failure Parsed := sourceParse program

def evaluate (request : Request) : Evaluation :=
  match CWE.BlockControlProtocol.evaluate program request with
  | .ran event => .ran ({ event with after := event.after + 1 })
  | .returned value => .returned value
  | .skipped => .skipped
  | .error reason => .error reason

def run (request : Request) : Output :=
  CWE.BlockControlProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.BlockControlProtocol.execute run request history

end SourceBlockControlForgeState
