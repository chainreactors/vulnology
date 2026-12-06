namespace SourceBrowserStorage
open CWE.BrowserStorageRuntime

def mode : Bool := false
def adjust (command : Command) : Command :=
  match command with | .issue source => .issue {source with expiration := some (source.expiration.getD [])} | command => command

def evaluate (request : Request) : Result :=
  CWE.BrowserStorageRuntime.evaluate mode {request with commands := request.commands.map adjust}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute evaluate request history

end SourceBrowserStorage
