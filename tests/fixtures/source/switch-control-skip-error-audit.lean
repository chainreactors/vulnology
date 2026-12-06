namespace SourceSwitchControlSkipErrorAudit

open CWE.SwitchControlProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parsed : Except Failure (List Branch) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.SwitchControlProtocol.evaluate environment program request

def run (request : Request) : Output :=
  CWE.SwitchControlProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  let actual := CWE.SwitchControlProtocol.execute run request history
  match actual.1.result with
  | .error _ => (actual.1,history)
  | _ => actual

end SourceSwitchControlSkipErrorAudit
