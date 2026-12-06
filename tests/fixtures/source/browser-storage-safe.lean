namespace SourceBrowserStorage
open CWE.BrowserStorageRuntime

def mode : Bool := true

def evaluate (request : Request) : Result :=
  CWE.BrowserStorageRuntime.evaluate mode request
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute evaluate request history

end SourceBrowserStorage
