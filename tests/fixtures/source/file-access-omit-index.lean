namespace SourceFileAccess
open CWE.FileAccessRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  let result := CWE.FileAccessRuntime.evaluate mode request
  {result with state := {result.state with trace := result.state.trace.filter (fun event =>
    match event with | .indexed _ _ _ => false | _ => true)}}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.FileAccessRuntime.execute evaluate request history

end SourceFileAccess
