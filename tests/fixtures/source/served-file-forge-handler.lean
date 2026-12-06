namespace SourceServedFile
open CWE.ServedFileRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  CWE.ServedFileRuntime.evaluate mode {request with policy := request.policy.map (fun approved => {approved with catalog := approved.catalog.map (fun catalog => catalog.map (fun entry => match entry with | (extension,.unhandled) => (extension,.specific .preprocess) | entry => entry))})}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.ServedFileRuntime.execute evaluate request history

end SourceServedFile
