namespace SourceExternalIdentity

open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime

def program : Program := .checked

def evaluate (environment : Environment) (response : Option (Option Reply)) (machine : Machine) (request : Request) :
    Machine × Result :=
  let (next, result) := ExternalIdentityRuntime.evaluate program environment response machine request
  match result with
  | .unavailable _ original => (next, .unavailable .unknownResponse original)
  | .completed known observation =>
    (next, .completed known { observation with failure := observation.failure.map (fun _ => .unknownResponse) })

def execute (environment : Environment) (response : Option (Option Reply)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment response machine request) history

end SourceExternalIdentity
