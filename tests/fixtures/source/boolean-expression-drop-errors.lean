namespace SourceBooleanExpressionDropErrors

open CWE.BooleanExpressionProtocol

def environment : Environment := approved

def program : Program := varying

def reporting : Reporting := .exact

def parsed : Except Failure (Expression) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.BooleanExpressionProtocol.evaluate environment program request

def run (request : Request) : Output :=
  let output := CWE.BooleanExpressionProtocol.present reporting (evaluate request)
  match output.result with
  | .error _ => {output with result := .returned false}
  | _ => output

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.BooleanExpressionProtocol.execute run request history

end SourceBooleanExpressionDropErrors
