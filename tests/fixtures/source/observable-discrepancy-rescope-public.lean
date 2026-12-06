namespace SourceObservableDiscrepancy

open CWE.ObservableDiscrepancyRuntime

def catalog : Catalog := [(0, ⟨true, false, true, none⟩), (1, ⟨true, false, true, some 41⟩)]

def evaluate (request : Request) : Evaluation :=
  CWE.ObservableDiscrepancyRuntime.evaluate catalog {request with policy := request.policy.map (fun policy => {policy with requiresSame := false})}

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.ObservableDiscrepancyRuntime.execute evaluate request history

end SourceObservableDiscrepancy
