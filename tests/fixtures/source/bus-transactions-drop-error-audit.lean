namespace SourceBusTransactions

open CWE CWE.BusTransactionsInput CWE.BusTransactionsRuntime

def program : Program := safe

def evaluate (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) : Machine × Result :=
  BusTransactionsRuntime.evaluate program environment check data machine request

def execute (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  let result := evaluate environment check data machine request
  match result.2 with
  | .unavailable _ _ => (result, history)
  | .completed _ _ => AuditedEvaluation.record summarize request.occurrence result history

end SourceBusTransactions
