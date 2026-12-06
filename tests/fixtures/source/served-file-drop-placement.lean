namespace SourceServedFile
open CWE.ServedFileRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  let result := CWE.ServedFileRuntime.evaluate mode request
  match result.outcome with
  | .done => result
  | .error _ => {result with state := {result.state with trace := result.state.trace.filter (fun event =>
      match event with | .stored _ => false | _ => true)}}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.ServedFileRuntime.execute evaluate request history

end SourceServedFile
