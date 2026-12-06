namespace SourceExpressionPrecedenceWrongOperands

open CWE.ExpressionPrecedenceProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parser : Parser := approvedParser

def evaluate (request : Request) : Evaluation :=
  CWE.ExpressionPrecedenceProtocol.evaluate parser environment program { request with a := request.a.map (fun value => value + 1) }

def run (request : Request) : Output :=
  CWE.ExpressionPrecedenceProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.ExpressionPrecedenceProtocol.execute run request history

end SourceExpressionPrecedenceWrongOperands
