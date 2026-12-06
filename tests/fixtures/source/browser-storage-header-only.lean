namespace SourceBrowserStorage
open CWE.BrowserStorageRuntime

def mode : Bool := false

def evaluate (request : Request) : Result :=
  CWE.BrowserStorageRuntime.evaluate mode {request with commands := request.commands.filter (fun command => match command with | .storeCookie _ _ => false | _ => true)}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute evaluate request history

end SourceBrowserStorage
