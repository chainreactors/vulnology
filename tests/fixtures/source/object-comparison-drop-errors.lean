namespace SourceObjectComparison

open CWE.ObjectComparisonProtocol

def program : Program := .apply .contents

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  CWE.ObjectComparisonProtocol.evaluate program request

def run (request : Request) : Output request.occurrence :=
  CWE.ObjectComparisonRuntime.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  let result := CWE.ObjectComparisonRuntime.execute run input history
  match result.1.result with
  | .error _ => (result.1, history)
  | .value _ => result

end SourceObjectComparison
