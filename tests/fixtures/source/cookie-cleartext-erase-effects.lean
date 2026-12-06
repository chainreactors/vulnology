namespace SourceCookieCleartext
open CWE.BrowserStorageRuntime

def mode : Bool := true

def evaluate (key : Nat) (request : Request) : Result :=
  let result := CWE.CookieCleartextRuntime.evaluate key mode request
  match result.outcome with
  | .done => result
  | .error reason => {result with state := {result.state with entries := [],packets := [],trace := [.failed reason]}}
def execute (key : Nat) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute (evaluate key) request history

end SourceCookieCleartext
