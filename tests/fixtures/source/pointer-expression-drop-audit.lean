namespace SourcePointerExpressions

open CWE.PointerExpressionProtocol

def program : Program := repaired

def run (environment : Environment) (request : Request) : Result :=
  CWE.PointerExpressionProtocol.run program environment request

def execute (environment : Option Environment) (input : RawInput) (history : List Audit) : Result × List Audit :=
  let result := CWE.PointerExpressionProtocol.execute run environment input history
  (result.1, history)

end SourcePointerExpressions
