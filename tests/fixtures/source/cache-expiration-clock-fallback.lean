namespace SourceCacheExpiration

open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime

def program : Program := .resetOrigin

def evaluate (environment : Environment) (cache : Cache) (request : Request) : Cache × Result :=
  CacheExpirationRuntime.evaluate program { environment with now := some (environment.now.getD 0) } cache request

def execute (environment : Environment) (cache : Cache) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Cache × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment cache request) history

end SourceCacheExpiration
