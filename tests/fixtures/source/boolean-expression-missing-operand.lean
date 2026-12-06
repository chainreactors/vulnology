namespace SourceBooleanExpressionMissingOperand

open CWE.BooleanExpressionProtocol

def environment : Environment := approved

def program : Program := .expression (some (.equal none (some .input)))

def reporting : Reporting := .exact

def parsed : Except Failure (Expression) := sourceParse program

def evaluate (request : Request) : Evaluation :=
  CWE.BooleanExpressionProtocol.evaluate environment program request

def run (request : Request) : Output :=
  CWE.BooleanExpressionProtocol.present reporting (evaluate request)

def execute (request : Request) (history : List Audit) : Output × List Audit :=
  CWE.BooleanExpressionProtocol.execute run request history

end SourceBooleanExpressionMissingOperand
