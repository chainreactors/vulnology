namespace SourceBusTransactions

open CWE CWE.BusTransactionsInput CWE.BusTransactionsRuntime

def program : Program := safe

def evaluate (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) : Machine × Result :=
  let (next, result) := BusTransactionsRuntime.evaluate program environment check data machine request
  ({ next with committed := machine.committed }, result)

def execute (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment check data machine request) history

end SourceBusTransactions
