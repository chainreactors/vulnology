namespace SourceRegularExpressionDropErrors

open CWE.RegularExpressionRuntime

def approval : Approval := exactApproval

def evaluate (program : Program) (request : Request) : Evaluation :=
  match CWE.RegularExpressionRuntime.evaluate program request with
  | .error _ _ => .returned false
  | .ran execution => match execution.result with
    | .invalid _ => .returned false
    | .matched _ => .ran execution
  | .returned value => .returned value

def run (program : Program) (reporting : Reporting) (request : Request) : Output :=
  CWE.RegularExpressionRuntime.present reporting (evaluate program request)

def execute (program : Program) (reporting : Reporting) (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.RegularExpressionRuntime.execute (run program reporting) request history

end SourceRegularExpressionDropErrors
