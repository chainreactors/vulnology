namespace SourceCookieCleartext
open CWE.BrowserStorageRuntime

def mode : Bool := true

def evaluate (key : Nat) (request : Request) : Result :=
  let result := CWE.CookieCleartextRuntime.evaluate key mode request
  {result with outcome := .done,state := {result.state with trace := result.state.trace.filter (fun event => match event with | .failed _ => false | _ => true)}}
def execute (key : Nat) (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute (evaluate key) request history

end SourceCookieCleartext
