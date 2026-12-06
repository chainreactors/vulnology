namespace SourceServedFile
open CWE.ServedFileRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  CWE.ServedFileRuntime.evaluate mode request
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.ServedFileRuntime.execute evaluate request history

end SourceServedFile
