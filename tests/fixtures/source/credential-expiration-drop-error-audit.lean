namespace SourceCredentialExpiration

open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime

def program : Program := .checked

def evaluate (environment : Environment) (counter : Counter) (request : Request) : Counter × Result :=
  CredentialExpirationRuntime.evaluate program environment counter request

def execute (environment : Environment) (counter : Counter) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Counter × Result) × List (AuditedEvaluation.Audit Summary) :=
  let result := evaluate environment counter request
  match result.2 with
  | .unavailable _ _ => (result, history)
  | .completed _ _ => AuditedEvaluation.record summarize request.occurrence result history

end SourceCredentialExpiration
