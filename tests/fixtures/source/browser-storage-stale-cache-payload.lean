namespace SourceBrowserStorage
open CWE.BrowserStorageRuntime

def mode : Bool := false

def evaluate (request : Request) : Result :=
  let result := CWE.BrowserStorageRuntime.evaluate mode request
  {result with state := {result.state with entries := result.state.entries.map (fun entry => match entry with
    | .cache value => .cache {value with payload := value.response.parts.flatMap Part.payload}
    | entry => entry)}}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.BrowserStorageRuntime.execute evaluate request history

end SourceBrowserStorage
