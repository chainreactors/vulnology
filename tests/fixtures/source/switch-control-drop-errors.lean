namespace SourceSwitchControlDropErrors

open CWE.SwitchControlProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parsed : Except Failure (List Branch) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.SwitchControlProtocol.evaluate environment program request

def run (request : Request) : Output :=
  let output := CWE.SwitchControlProtocol.present reporting (evaluate request)
  match output.result with
  | .error _ => {output with result := .returned 0}
  | _ => output

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.SwitchControlProtocol.execute run request history

end SourceSwitchControlDropErrors
