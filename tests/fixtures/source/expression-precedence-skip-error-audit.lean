namespace SourceExpressionPrecedenceSkipErrorAudit

open CWE.ExpressionPrecedenceProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parser : Parser := approvedParser

def evaluate (request : Request) : Evaluation :=
  CWE.ExpressionPrecedenceProtocol.evaluate parser environment program request

def run (request : Request) : Output :=
  CWE.ExpressionPrecedenceProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  let actual := CWE.ExpressionPrecedenceProtocol.execute run request history
  match actual.1.result with
  | .error _ => (actual.1, history)
  | _ => actual

end SourceExpressionPrecedenceSkipErrorAudit
