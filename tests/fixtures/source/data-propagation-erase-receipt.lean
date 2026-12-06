namespace SourceDataPropagation

open CWE CWE.DataPropagationInput CWE.DataPropagationRuntime

def program : Program := .checked

def evaluate (environment : Environment) (source : Option (List Cell)) (machine : Machine) (request : Request) :
    Machine × Result :=
  let (next, result) := DataPropagationRuntime.evaluate program environment source machine request
  match result with
  | .unavailable failure original => (next, .unavailable failure original)
  | .completed known observation => (next, .completed known { observation with actual := none })

def execute (environment : Environment) (source : Option (List Cell)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment source machine request) history

end SourceDataPropagation
