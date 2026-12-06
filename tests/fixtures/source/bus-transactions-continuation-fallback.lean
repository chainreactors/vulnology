namespace SourceBusTransactions

open CWE CWE.BusTransactionsInput CWE.BusTransactionsRuntime

def program : Program := safe

def evaluate (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) : Machine × Result :=
  let rows := environment.transactions.map (List.map fun (key, value) =>
    (key, value.map fun entry => { entry with continuation := some (entry.continuation.getD []) }))
  BusTransactionsRuntime.evaluate program { environment with transactions := rows } check data machine request

def execute (environment : Environment) (check : Option CheckStatus) (data : Option (Option Nat))
    (machine : Machine) (request : Request) (history : List (AuditedEvaluation.Audit Summary)) :
    (Machine × Result) × List (AuditedEvaluation.Audit Summary) :=
  AuditedEvaluation.record summarize request.occurrence (evaluate environment check data machine request) history

end SourceBusTransactions
