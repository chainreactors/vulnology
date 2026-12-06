namespace SourceRegularExpressionAdaptPolicy

open CWE.RegularExpressionRuntime

def approval : Approval := { exactApproval with expectedMatch := fun _ => true, allowed := fun _ => true }

def evaluate (program : Program) (request : Request) : Evaluation :=
  CWE.RegularExpressionRuntime.evaluate program request

def run (program : Program) (reporting : Reporting) (request : Request) : Output :=
  CWE.RegularExpressionRuntime.present reporting (evaluate program request)

def execute (program : Program) (reporting : Reporting) (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.RegularExpressionRuntime.execute (run program reporting) request history

end SourceRegularExpressionAdaptPolicy
