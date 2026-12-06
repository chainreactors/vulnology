namespace SourceCacheExpiration

open CWE CWE.CacheExpirationInput CWE.CacheExpirationRuntime

def program : Program := .repair

def evaluate (environment : Environment) (cache : Cache) (request : Request) : Cache × Result :=
  let policies := match environment.policies with
    | none => some [((request.snapshot, request.entry), ⟨0, 1000000⟩)]
    | some rows => some rows
  CacheExpirationRuntime.evaluate program { environment with policies := policies } cache request

def execute (environment : Environment) (cache : Cache) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Cache × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment cache request) history

end SourceCacheExpiration
