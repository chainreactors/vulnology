namespace SourceFileAccess
open CWE.FileAccessRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  let result := CWE.FileAccessRuntime.evaluate mode request
  match result.outcome with
  | .done => result
  | .error reason => {result with state := ⟨CWE.FileInformationRuntime.initial [],0,[.failed reason]⟩}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.FileAccessRuntime.execute evaluate request history

end SourceFileAccess
