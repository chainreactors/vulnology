namespace SourceCredentialExpiration

open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime

def program : Program := .reportOnly

def evaluate (environment : Environment) (counter : Counter) (request : Request) : Counter × Result :=
  let result := CredentialExpirationRuntime.evaluate program environment counter request
  match result.2 with
  | .unavailable failure original => (result.1, .unavailable failure original)
  | .completed known observation =>
    (result.1, .completed known { observation with assessments := [⟨known.key, known.context, false⟩] })

def execute (environment : Environment) (counter : Counter) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Counter × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment counter request) history

end SourceCredentialExpiration
