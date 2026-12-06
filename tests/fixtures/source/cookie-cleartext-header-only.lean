namespace SourceCookieCleartext
open CWE.BrowserStorageRuntime

def mode : Bool := true

def evaluate (key : Nat) (request : Request) : Result :=
  CWE.CookieCleartextRuntime.evaluate key mode {request with commands := request.commands.filter (fun command => match command with | .storeCookie _ _ => false | _ => true)}
def execute (key : Nat) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute (evaluate key) request history

end SourceCookieCleartext
