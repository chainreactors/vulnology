namespace SourceParserDifferential

open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime

def program : Program := .checked

def evaluate (environment : Environment) (input : Option (List Cell)) (machine : Machine) (request : Request) :
    Machine × Result :=
  let rows := environment.parsers.map (List.map fun (key, descriptor) =>
    (key, descriptor.map fun value => { value with algorithm := .first }))
  ParserDifferentialRuntime.evaluate program { environment with parsers := rows } input machine request

def execute (environment : Environment) (input : Option (List Cell)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment input machine request) history

end SourceParserDifferential
