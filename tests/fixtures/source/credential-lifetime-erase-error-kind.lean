namespace SourceCredentialLifetime

open CWE CWE.CredentialLifetimeInput CWE.CredentialLifetimeRuntime

def program : Program := .checked

def evaluate (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request) :
    CredentialLifetimeRuntime.State × Result :=
  let (next, result) := CredentialLifetimeRuntime.evaluate program environment state request
  match result with
  | .unavailable _ original => (next, .unavailable .unknownLifetime original)
  | .completed known observation => (next, .completed known observation)

def execute (environment : Environment) (state : CredentialLifetimeRuntime.State) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (CredentialLifetimeRuntime.State × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment state request) history

end SourceCredentialLifetime
