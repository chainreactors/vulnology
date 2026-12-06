namespace SourceTypedComparison

open CWE.TypedComparisonProtocol

def program : Program := .normalizeIntegers

def run (request : Request) : Result := CWE.TypedComparisonProtocol.run program request

def execute (input : RawInput) (history : List Audit) : Result × List Audit :=
  CWE.TypedComparisonProtocol.execute run input history

end SourceTypedComparison
