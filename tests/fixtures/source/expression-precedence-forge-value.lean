namespace SourceExpressionPrecedenceForgeValue

open CWE.ExpressionPrecedenceProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parser : Parser := approvedParser

def evaluate (request : Request) : Evaluation :=
  match CWE.ExpressionPrecedenceProtocol.evaluate parser environment program request with
  | .computed event => .computed ({ event with value := event.value + 1 })
  | .returned value => .returned value
  | .textOnly => .textOnly
  | .error reason => .error reason

def run (request : Request) : Output :=
  CWE.ExpressionPrecedenceProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.ExpressionPrecedenceProtocol.execute run request history

end SourceExpressionPrecedenceForgeValue
