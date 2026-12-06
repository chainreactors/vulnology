namespace SourceCacheExpiration

open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime

def program : Program := .repair

def evaluate (environment : Environment) (cache : Cache) (request : Request) : Cache × Result :=
  let entries := cache.entries.map fun (key, entry) =>
    (key, { entry with configuration := some (entry.configuration.getD .absent) })
  CacheExpirationRuntime.evaluate program environment { cache with entries := entries } request

def execute (environment : Environment) (cache : Cache) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Cache × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment cache request) history

end SourceCacheExpiration
