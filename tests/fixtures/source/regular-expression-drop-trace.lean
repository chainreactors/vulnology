namespace SourceRegularExpressionDropTrace

open CWE.RegularExpressionRuntime

def approval : Approval := exactApproval

def evaluate (program : Program) (request : Request) : Evaluation :=
  match CWE.RegularExpressionRuntime.evaluate program request with
  | .error reason _ => .error reason []
  | .ran execution => .ran {execution with trace := []}
  | .returned value => .returned value

def run (program : Program) (reporting : Reporting) (request : Request) : Output :=
  CWE.RegularExpressionRuntime.present reporting (evaluate program request)

def execute (program : Program) (reporting : Reporting) (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.RegularExpressionRuntime.execute (run program reporting) request history

end SourceRegularExpressionDropTrace
