namespace SourceCookieCleartext
open CWE.BrowserStorageRuntime

def mode : Bool := true
def adjust (key : Nat) (command : Command) : Command :=
  match command with | .issue source => .issue (if source.expiration = some [] then CWE.CookieCleartextRuntime.adaptSource key source else source) | command => command

def evaluate (key : Nat) (request : Request) : Result :=
  CWE.BrowserStorageRuntime.evaluate false {request with commands := request.commands.map (adjust key)}
def execute (key : Nat) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute (evaluate key) request history

end SourceCookieCleartext
