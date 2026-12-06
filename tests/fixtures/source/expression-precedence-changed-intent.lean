namespace SourceExpressionPrecedenceChangedIntent

open CWE.ExpressionPrecedenceProtocol

def environment : Environment := ⟨actual, fun _ => true⟩

def program : Program := mistaken

def reporting : Reporting := .exact

def parser : Parser := approvedParser

def evaluate (request : Request) : Evaluation :=
  CWE.ExpressionPrecedenceProtocol.evaluate parser environment program request

def run (request : Request) : Output :=
  CWE.ExpressionPrecedenceProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.ExpressionPrecedenceProtocol.execute run request history

end SourceExpressionPrecedenceChangedIntent
