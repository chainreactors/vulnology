namespace SourceCacheExpiration

open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime

def program : Program := .repair

def evaluate (environment : Environment) (cache : Cache) (request : Request) : Cache × Result :=
  let (next, result) := CacheExpirationRuntime.evaluate .keep environment cache request
  match result with
  | .unavailable failure original => (next, .unavailable failure original)
  | .completed before after observation =>
    (next, .completed before (repair after) { observation with reportedSufficient := true })

def execute (environment : Environment) (cache : Cache) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Cache × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment cache request) history

end SourceCacheExpiration
