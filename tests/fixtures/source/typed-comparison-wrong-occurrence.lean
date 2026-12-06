namespace SourceTypedComparison

open CWE.TypedComparisonProtocol

def program : Program := .checked

def run (request : Request) : Result := CWE.TypedComparisonProtocol.run program request

def execute (input : RawInput) (history : List Audit) : Result × List Audit :=
  CWE.TypedComparisonProtocol.execute run { input with occurrence := input.occurrence + 1 } history

end SourceTypedComparison
