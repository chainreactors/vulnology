namespace SourceClassComparison

open CWE.ClassComparisonProtocol

def program : Program := .apply .identity

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  CWE.ClassComparisonProtocol.evaluate program request

def run (request : Request) : Output request.occurrence :=
  CWE.ObjectComparisonRuntime.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  let result := CWE.ObjectComparisonRuntime.execute run input history
  match result.1.result with
  | .error _ => (result.1, history)
  | .value _ => result

end SourceClassComparison
