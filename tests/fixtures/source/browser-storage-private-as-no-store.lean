namespace SourceBrowserStorage
open CWE.BrowserStorageRuntime

def mode : Bool := false
def adjust (command : Command) : Command :=
  match command with | .respond source => .respond {source with headers := source.headers.map (fun directives => directives.map (fun directive => match directive with | .privateCache => .noStore | directive => directive))} | command => command

def evaluate (request : Request) : Result :=
  CWE.BrowserStorageRuntime.evaluate mode {request with commands := request.commands.map adjust}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute evaluate request history

end SourceBrowserStorage
