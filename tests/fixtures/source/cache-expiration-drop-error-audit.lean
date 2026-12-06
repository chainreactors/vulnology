namespace SourceCacheExpiration

open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime

def program : Program := .repair

def evaluate (environment : Environment) (cache : Cache) (request : Request) : Cache × Result :=
  CacheExpirationRuntime.evaluate program environment cache request

def execute (environment : Environment) (cache : Cache) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Cache × Result) × List (AuditedEvaluation.Audit Summary) :=
  let result := evaluate environment cache request
  match result.2 with
  | .unavailable _ _ => (result, history)
  | .completed _ _ _ => AuditedEvaluation.record summarize request.occurrence result history

end SourceCacheExpiration
