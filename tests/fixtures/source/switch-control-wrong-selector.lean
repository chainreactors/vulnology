namespace SourceSwitchControlWrongSelector

open CWE.SwitchControlProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parsed : Except Failure (List Branch) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.SwitchControlProtocol.evaluate environment program {request with selector := request.selector.map (fun selector => selector + 1)}

def run (request : Request) : Output :=
  CWE.SwitchControlProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.SwitchControlProtocol.execute run request history

end SourceSwitchControlWrongSelector
