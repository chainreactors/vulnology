namespace SourceBooleanExpressionForgeValue

open CWE.BooleanExpressionProtocol

def environment : Environment := approved

def program : Program := varying

def reporting : Reporting := .exact

def parsed : Except Failure (Expression) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  match CWE.BooleanExpressionProtocol.evaluate environment program request with
  | .computed event => .computed ({event with value := !event.value})
  | .returned value => .returned value
  | .error reason => .error reason

def run (request : Request) : Output :=
  CWE.BooleanExpressionProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.BooleanExpressionProtocol.execute run request history

end SourceBooleanExpressionForgeValue
