namespace SourceStringComparison

open CWE.StringComparisonProtocol

def environment : Environment := .referenceSymbol

def program : Program := .apply .contentMethod

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  .compared ⟨.contentMethod, primitive environment .contentMethod request.left request.left⟩

def run (request : Request) : Output request.occurrence :=
  CWE.ObjectComparisonRuntime.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.ObjectComparisonRuntime.execute run input history

end SourceStringComparison
