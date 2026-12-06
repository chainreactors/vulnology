namespace SourceFileAccess
open CWE.FileAccessRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  CWE.FileAccessRuntime.evaluate mode request
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.FileAccessRuntime.execute evaluate request history

end SourceFileAccess
