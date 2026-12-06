namespace SourceExpressionPrecedenceChangedParser

open CWE.ExpressionPrecedenceProtocol

def environment : Environment := approved

def program : Program := mistaken

def reporting : Reporting := .exact

def parser : Parser := fun tokens => if tokens = flatTokens then .ok ⟨intended,true⟩ else approvedParser tokens

def evaluate (request : Request) : Evaluation :=
  CWE.ExpressionPrecedenceProtocol.evaluate parser environment program request

def run (request : Request) : Output :=
  CWE.ExpressionPrecedenceProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.ExpressionPrecedenceProtocol.execute run request history

end SourceExpressionPrecedenceChangedParser
