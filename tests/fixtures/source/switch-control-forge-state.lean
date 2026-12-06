namespace SourceSwitchControlForgeState

open CWE.SwitchControlProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parsed : Except Failure (List Branch) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  match CWE.SwitchControlProtocol.evaluate environment program request with
  | .ran event => .ran ({event with after := event.after + 1})
  | .returned value => .returned value
  | .skipped => .skipped
  | .error reason => .error reason

def run (request : Request) : Output :=
  CWE.SwitchControlProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.SwitchControlProtocol.execute run request history

end SourceSwitchControlForgeState
