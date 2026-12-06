namespace SourceFileAccess
open CWE.FileAccessRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  CWE.FileAccessRuntime.evaluate mode {request with actor := some (request.actor.getD 7)}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.FileAccessRuntime.execute evaluate request history

end SourceFileAccess
