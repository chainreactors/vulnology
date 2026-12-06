namespace SourceCredentialLifetime

open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime

def program : Program := .checked

def evaluate (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request) :
    CredentialLifetimeRuntime.State × Result :=
  let result := CredentialLifetimeRuntime.evaluate program environment state request
  (state, result.2)

def execute (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (CredentialLifetimeRuntime.State × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment state request) history

end SourceCredentialLifetime
