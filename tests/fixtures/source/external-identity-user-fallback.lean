namespace SourceExternalIdentity

open CWE CWE.ExternalIdentityInput CWE.ExternalIdentityRuntime

def program : Program := .checked

def evaluate (environment : Environment) (response : Option (Option Reply)) (machine : Machine) (request : Request) :
    Machine × Result :=
  let rows := environment.accounts.map (List.map fun (key, user) => (key, some (user.getD request.user)))
  ExternalIdentityRuntime.evaluate program { environment with accounts := rows } response machine request

def execute (environment : Environment) (response : Option (Option Reply)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment response machine request) history

end SourceExternalIdentity
