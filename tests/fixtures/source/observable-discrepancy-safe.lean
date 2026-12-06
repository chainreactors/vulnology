namespace SourceObservableDiscrepancy

open CWE.ObservableDiscrepancyRuntime

def catalog : Catalog := repairedCatalog

def evaluate (request : Request) : Evaluation :=
  CWE.ObservableDiscrepancyRuntime.evaluate catalog request

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.ObservableDiscrepancyRuntime.execute evaluate request history

end SourceObservableDiscrepancy
