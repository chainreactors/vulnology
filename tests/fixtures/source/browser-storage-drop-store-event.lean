namespace SourceBrowserStorage
open CWE.BrowserStorageRuntime

def mode : Bool := false

def evaluate (request : Request) : Result :=
  let result := CWE.BrowserStorageRuntime.evaluate mode request
  {result with state := {result.state with trace := result.state.trace.filter (fun event => match event with | .cacheStored _ | .cookieStored _ => false | _ => true)}}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute evaluate request history

end SourceBrowserStorage
