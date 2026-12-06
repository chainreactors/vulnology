namespace SourceSwitchControlReturnStop

open CWE.SwitchControlProtocol

def environment : Environment := approved

def program : Program := .switch (some [.label (.caseOf 0),.statement first,.returnSwitch,.label (.caseOf 1),.statement second,.breakSwitch,.label .defaultCase,.statement .noop,.breakSwitch])

def reporting : Reporting := .exact

def parsed : Except Failure (List Branch) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.SwitchControlProtocol.evaluate environment program request

def run (request : Request) : Output :=
  CWE.SwitchControlProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.SwitchControlProtocol.execute run request history

end SourceSwitchControlReturnStop
