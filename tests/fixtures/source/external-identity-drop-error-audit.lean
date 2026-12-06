namespace SourceExternalIdentity

open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime

def program : Program := .checked

def evaluate (environment : Environment) (response : Option (Option Reply)) (machine : Machine) (request : Request) :
    Machine × Result :=
  ExternalIdentityRuntime.evaluate program environment response machine request

def execute (environment : Environment) (response : Option (Option Reply)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  let result := evaluate environment response machine request
  match result.2 with
  | .unavailable _ _ => (result, history)
  | .completed _ observation =>
    if observation.failure.isSome then (result, history)
    else AuditedEvaluation.record summarize request.occurrence result history

end SourceExternalIdentity
