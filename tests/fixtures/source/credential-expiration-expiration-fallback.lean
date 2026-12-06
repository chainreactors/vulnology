namespace SourceCredentialExpiration

open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime

def program : Program := .checked

def evaluate (environment : Environment) (counter : Counter) (request : Request) : Counter × Result :=
  CredentialExpirationRuntime.evaluate program { environment with registry := environment.registry.map (fun rows => rows.map (fun row => (row.1, { row.2 with expiration := some (row.2.expiration.getD .never) }))) } counter request

def execute (environment : Environment) (counter : Counter) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Counter × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment counter request) history

end SourceCredentialExpiration
