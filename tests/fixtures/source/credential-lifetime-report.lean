namespace SourceCredentialLifetime

open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime

def program : Program := .reportOnly

def evaluate (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request) :
    CredentialLifetimeRuntime.State × Result :=
  CredentialLifetimeRuntime.evaluate program environment state request

def execute (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (CredentialLifetimeRuntime.State × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment state request) history

end SourceCredentialLifetime
