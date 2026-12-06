namespace SourceTypedComparison

open CWE.TypedComparisonProtocol

def program : Program := .checked

def run (request : Request) : Result := CWE.TypedComparisonProtocol.run program request

def execute (input : RawInput) (history : List Audit) : Result × List Audit :=
  let result := CWE.TypedComparisonProtocol.execute run input history
  (result.1, history)

end SourceTypedComparison
