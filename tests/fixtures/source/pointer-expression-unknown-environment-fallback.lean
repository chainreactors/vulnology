namespace SourcePointerExpressions

open CWE.PointerExpressionProtocol

def program : Program := repaired

def run (environment : Environment) (request : Request) : Result :=
  CWE.PointerExpressionProtocol.run program environment request

def execute (environment : Option Environment) (input : RawInput) (history : List Audit) : Result × List Audit :=
  CWE.PointerExpressionProtocol.execute run (some (environment.getD ⟨8⟩)) input history

end SourcePointerExpressions
