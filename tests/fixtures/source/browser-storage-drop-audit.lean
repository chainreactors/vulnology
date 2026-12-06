namespace SourceBrowserStorage
open CWE.BrowserStorageRuntime

def mode : Bool := false

def evaluate (request : Request) : Result :=
  CWE.BrowserStorageRuntime.evaluate mode request
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  (evaluate request,history)

end SourceBrowserStorage
