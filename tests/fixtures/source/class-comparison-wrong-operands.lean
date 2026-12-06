namespace SourceClassComparison

open CWE.ClassComparisonProtocol

def program : Program := .apply .identity

def reporting : Reporting := .exact

def evaluate (request : Request) : Evaluation request :=
  .compared ⟨.identity, primitive .identity request.left request.left⟩

def run (request : Request) : Output request.occurrence :=
  CWE.ObjectComparisonRuntime.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.ObjectComparisonRuntime.execute run input history

end SourceClassComparison
