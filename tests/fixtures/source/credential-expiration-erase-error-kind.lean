namespace SourceCredentialExpiration

open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime

def program : Program := .checked

def evaluate (environment : Environment) (counter : Counter) (request : Request) : Counter × Result :=
  let result := CredentialExpirationRuntime.evaluate program environment counter request
  match result.2 with
  | .unavailable _ original => (result.1, .unavailable .unknownClock original)
  | .completed known observation => (result.1, .completed known observation)

def execute (environment : Environment) (counter : Counter) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Counter × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment counter request) history

end SourceCredentialExpiration
