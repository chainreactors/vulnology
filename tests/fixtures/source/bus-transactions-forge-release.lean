namespace SourceBusTransactions

open CWE CWE.BusTransactionsInput CWE.BusTransactionsRuntime

def program : Program := unbounded

def evaluate (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) : Machine × Result :=
  let (next, result) := BusTransactionsRuntime.evaluate program environment check data machine request
  match result with
  | .unavailable failure original => (next, .unavailable failure original)
  | .completed known observation =>
    (next, .completed known { observation with request := observation.request.map fun value => { value with forecastRelease := some value.cycle } })

def execute (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment check data machine request) history

end SourceBusTransactions
