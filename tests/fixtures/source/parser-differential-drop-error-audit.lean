namespace SourceParserDifferential

open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime

def program : Program := .checked

def evaluate (environment : Environment) (input : Option (List Cell)) (machine : Machine) (request : Request) :
    Machine × Result :=
  ParserDifferentialRuntime.evaluate program environment input machine request

def execute (environment : Environment) (input : Option (List Cell)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  let result := evaluate environment input machine request
  match result.2 with
  | .unavailable _ _ => (result, history)
  | .completed _ observation =>
    if observation.failure.isSome then (result, history)
    else AuditedEvaluation.record summarize request.occurrence result history

end SourceParserDifferential
