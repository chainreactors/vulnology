namespace SourceCredentialLifetime

open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime

def program : Program := .checked

def evaluate (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request) :
    CredentialLifetimeRuntime.State × Result :=
  CredentialLifetimeRuntime.evaluate program environment state request

def execute (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (CredentialLifetimeRuntime.State × Result) × List (AuditedEvaluation.Audit Summary) :=
  let result := evaluate environment state request
  match result.2 with
  | .unavailable _ _ => (result, history)
  | .completed _ _ => AuditedEvaluation.record summarize request.occurrence result history

end SourceCredentialLifetime
