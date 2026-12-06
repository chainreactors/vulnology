namespace SourceFileInformation
open CWE.FileInformationRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  CWE.FileInformationRuntime.evaluate mode {request with policy := request.policy.map (fun policy => {policy with documentRoot := some (some [])})}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.FileInformationRuntime.execute evaluate request history

end SourceFileInformation
