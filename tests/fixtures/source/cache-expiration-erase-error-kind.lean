namespace SourceCacheExpiration

open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime

def program : Program := .repair

def evaluate (environment : Environment) (cache : Cache) (request : Request) : Cache × Result :=
  let (next, result) := CacheExpirationRuntime.evaluate program environment cache request
  match result with
  | .unavailable _ original => (next, .unavailable .unknownConfiguration original)
  | .completed before after observation => (next, .completed before after observation)

def execute (environment : Environment) (cache : Cache) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Cache × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment cache request) history

end SourceCacheExpiration
