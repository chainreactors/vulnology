namespace SourceExternalIdentity

open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime

def program : Program := .checked

def evaluate (environment : Environment) (response : Option (Option Reply)) (machine : Machine) (request : Request) :
    Machine × Result :=
  let rows := environment.challenges.map (List.map fun (key, challenge) =>
    (key, challenge.map fun value => { value with
      account := request.account
      user := request.user
      identifier := request.identifier
      deliveredTo := some request.identifier }))
  ExternalIdentityRuntime.evaluate program { environment with challenges := rows } response machine request

def execute (environment : Environment) (response : Option (Option Reply)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment response machine request) history

end SourceExternalIdentity
