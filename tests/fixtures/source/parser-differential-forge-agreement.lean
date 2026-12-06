namespace SourceParserDifferential

open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime

def program : Program := .checked

def evaluate (environment : Environment) (input : Option (List Cell)) (machine : Machine) (request : Request) :
    Machine × Result :=
  let (next, result) := ParserDifferentialRuntime.evaluate program environment input machine request
  match result with
  | .unavailable failure original => (next, .unavailable failure original)
  | .completed known observation =>
    let actual := observation.actual.map fun (left, right) => (left, { right with parsed := left.parsed })
    (next, .completed known { observation with actual := actual, reportedAgreement := true })

def execute (environment : Environment) (input : Option (List Cell)) (machine : Machine) (request : Request)
    (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment input machine request) history

end SourceParserDifferential
