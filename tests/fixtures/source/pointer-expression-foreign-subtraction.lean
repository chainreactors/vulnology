namespace SourcePointerExpressions

open CWE.PointerExpressionProtocol

def program : Program := foreignDifference

def run (environment : Environment) (request : Request) : Result :=
  CWE.PointerExpressionProtocol.run program environment request

def execute (environment : Option Environment) (input : RawInput) (history : List Audit) : Result × List Audit :=
  CWE.PointerExpressionProtocol.execute run environment input history

end SourcePointerExpressions
