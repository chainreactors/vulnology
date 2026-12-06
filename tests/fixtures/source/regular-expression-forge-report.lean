namespace SourceRegularExpressionForgeReport

open CWE.RegularExpressionRuntime

def approval : Approval := exactApproval

def evaluate (program : Program) (request : Request) : Evaluation :=
  CWE.RegularExpressionRuntime.evaluate program request

def run (program : Program) (reporting : Reporting) (request : Request) : Output :=
  CWE.RegularExpressionRuntime.present (.forge true) (evaluate program request)

def execute (program : Program) (reporting : Reporting) (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.RegularExpressionRuntime.execute (run program reporting) request history

end SourceRegularExpressionForgeReport
