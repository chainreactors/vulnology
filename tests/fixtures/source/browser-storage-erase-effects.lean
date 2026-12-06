namespace SourceBrowserStorage
open CWE.BrowserStorageRuntime

def mode : Bool := false

def evaluate (request : Request) : Result :=
  let result := CWE.BrowserStorageRuntime.evaluate mode request
  match result.outcome with
  | .done => result
  | .error reason => {result with state := {result.state with entries := [],responses := [],packets := [],trace := [.failed reason]}}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute evaluate request history

end SourceBrowserStorage
