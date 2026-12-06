namespace SourceTypedComparison

open CWE.TypedComparisonProtocol

def program : Program := .checked

def run (request : Request) : Result := CWE.TypedComparisonProtocol.run program { request with right := request.left }

def execute (input : RawInput) (history : List Audit) : Result × List Audit :=
  CWE.TypedComparisonProtocol.execute run input history

end SourceTypedComparison
