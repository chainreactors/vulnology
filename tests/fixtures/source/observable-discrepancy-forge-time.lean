namespace SourceObservableDiscrepancy

open CWE.ObservableDiscrepancyRuntime

def catalog : Catalog := [(0, ⟨true, false, true, none⟩), (1, ⟨true, false, true, some 41⟩)]

def evaluate (request : Request) : Evaluation :=
  match CWE.ObservableDiscrepancyRuntime.evaluate catalog request with
  | .error reason => .error reason
  | .done prepared completed => .done prepared {completed with left := {completed.left with tick := 0}, right := {completed.right with tick := 0}}

def execute (request : Request) (history : List Audit) : Evaluation × List Audit :=
  CWE.ObservableDiscrepancyRuntime.execute evaluate request history

end SourceObservableDiscrepancy
