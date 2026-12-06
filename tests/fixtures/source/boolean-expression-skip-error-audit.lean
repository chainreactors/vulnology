namespace SourceBooleanExpressionSkipErrorAudit

open CWE.BooleanExpressionProtocol

def environment : Environment := approved

def program : Program := varying

def reporting : Reporting := .exact

def parsed : Except Failure (Expression) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.BooleanExpressionProtocol.evaluate environment program request

def run (request : Request) : Output :=
  CWE.BooleanExpressionProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  let actual := CWE.BooleanExpressionProtocol.execute run request history
  match actual.1.result with
  | .error _ => (actual.1,history)
  | _ => actual

end SourceBooleanExpressionSkipErrorAudit
