namespace SourceCredentialExpiration

open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime

def program : Program := .checked

def evaluate (environment : Environment) (counter : Counter) (request : Request) : Counter × Result :=
  let result := CredentialExpirationRuntime.evaluate program environment counter request
  (counter, result.2)

def execute (environment : Environment) (counter : Counter) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Counter × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment counter request) history

end SourceCredentialExpiration
