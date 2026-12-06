namespace SourceObjectComparison

open CWE.ObjectComparisonProtocol

def program : Program := .apply .contents

def reporting : Reporting := .forgeOperator .references

def evaluate (request : Request) : Evaluation request :=
  CWE.ObjectComparisonProtocol.evaluate program request

def run (request : Request) : Output request.occurrence :=
  CWE.ObjectComparisonRuntime.present reporting (evaluate request)

def execute (input : RawInput) (history : List Audit) : Output input.occurrence × List Audit :=
  CWE.ObjectComparisonRuntime.execute run input history

end SourceObjectComparison
