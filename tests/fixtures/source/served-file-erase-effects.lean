namespace SourceServedFile
open CWE.ServedFileRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  let result := CWE.ServedFileRuntime.evaluate mode request
  match result.outcome with
  | .done => result
  | .error reason => {result with state := ⟨CWE.FileInformationRuntime.initial [],0,[.failed reason]⟩}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.ServedFileRuntime.execute evaluate request history

end SourceServedFile
