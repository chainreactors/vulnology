namespace SourceExpressionPrecedenceDropErrors

open CWE.ExpressionPrecedenceProtocol

def environment : Environment := approved

def program : Program := repaired

def reporting : Reporting := .exact

def parser : Parser := approvedParser

def evaluate (request : Request) : Evaluation :=
  CWE.ExpressionPrecedenceProtocol.evaluate parser environment program request

def run (request : Request) : Output :=
  let output := CWE.ExpressionPrecedenceProtocol.present reporting (evaluate request)
  match output.result with
  | .error _ => { output with result := .returned 0 }
  | _ => output

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.ExpressionPrecedenceProtocol.execute run request history

end SourceExpressionPrecedenceDropErrors
