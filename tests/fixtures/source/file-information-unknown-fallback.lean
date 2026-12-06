namespace SourceFileInformation
open CWE.FileInformationRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  CWE.FileInformationRuntime.evaluate mode {request with actor := some (request.actor.getD 7)}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.FileInformationRuntime.execute evaluate request history

end SourceFileInformation
