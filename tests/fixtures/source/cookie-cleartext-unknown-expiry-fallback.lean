namespace SourceCookieCleartext
open CWE.BrowserStorageRuntime

def mode : Bool := true
def adjust (command : Command) : Command :=
  match command with | .issue source => .issue {source with expiration := some (source.expiration.getD [])} | command => command

def evaluate (key : Nat) (request : Request) : Result :=
  CWE.CookieCleartextRuntime.evaluate key mode {request with commands := request.commands.map adjust}
def execute (key : Nat) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute (evaluate key) request history

end SourceCookieCleartext
