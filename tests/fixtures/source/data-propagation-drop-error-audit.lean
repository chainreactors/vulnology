namespace SourceDataPropagation

open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime

def program : Program := .checked

def evaluate (environment : Environment) (source : Option (List Cell)) (machine : Machine) (request : Request) :
    Machine × Result :=
  DataPropagationRuntime.evaluate program environment source machine request

def execute (environment : Environment) (source : Option (List Cell)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  let result := evaluate environment source machine request
  match result.2 with
  | .unavailable _ _ => (result, history)
  | .completed _ observation =>
    if observation.failure.isSome then (result, history)
    else AuditedEvaluation.record summarize request.occurrence result history

end SourceDataPropagation
