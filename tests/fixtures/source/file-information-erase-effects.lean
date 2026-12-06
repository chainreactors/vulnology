namespace SourceFileInformation
open CWE.FileInformationRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  let result := CWE.FileInformationRuntime.evaluate mode request
  match result.outcome with
  | .done => result
  | .error reason => {result with state := ⟨[],[],[.failed reason]⟩}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.FileInformationRuntime.execute evaluate request history

end SourceFileInformation
