namespace SourceCredentialLifetime

open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime

def program : Program := .checked

def evaluate (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request) :
    CredentialLifetimeRuntime.State × Result :=
  let lifetimes := environment.lifetimes.map (List.map fun (key, observed) =>
    (key, some (observed.getD .never)))
  CredentialLifetimeRuntime.evaluate program { environment with lifetimes := lifetimes } state request

def execute (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (CredentialLifetimeRuntime.State × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment state request) history

end SourceCredentialLifetime
