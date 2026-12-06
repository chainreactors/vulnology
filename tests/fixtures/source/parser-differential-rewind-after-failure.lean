namespace SourceParserDifferential

open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime

def program : Program := .abortAfter

def evaluate (environment : Environment) (input : Option (List Cell)) (machine : Machine) (request : Request) :
    Machine × Result :=
  let (next, result) := ParserDifferentialRuntime.evaluate program environment input machine request
  match result with
  | .unavailable _ _ => (next, result)
  | .completed _ observation => (if observation.failure.isSome then machine else next, result)

def execute (environment : Environment) (input : Option (List Cell)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment input machine request) history

end SourceParserDifferential
