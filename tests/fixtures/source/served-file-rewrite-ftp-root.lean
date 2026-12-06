namespace SourceServedFile
open CWE.ServedFileRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  CWE.ServedFileRuntime.evaluate mode {request with policy := request.policy.map (fun approved => {approved with roots := fun _ => approved.roots .web})}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.ServedFileRuntime.execute evaluate request history

end SourceServedFile
