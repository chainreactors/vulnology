namespace SourceStringComparison

open CWE.StringComparisonProtocol

def environment : Environment := .referenceSymbol

def program : Program := .apply .contentMethod

def reporting : Reporting := .forgeOperator .symbolEq

def evaluate (request : Request) : Evaluation request :=
  CWE.StringComparisonProtocol.evaluate environment program request

def run (request : Request) : Output request.occurrence :=
  CWE.ObjectComparisonRuntime.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.ObjectComparisonRuntime.execute run input history

end SourceStringComparison
