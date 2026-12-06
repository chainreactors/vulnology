namespace SourceServedFile
open CWE.ServedFileRuntime

def mode : Bool := false
def evaluate (request : Request) : Result :=
  CWE.ServedFileRuntime.evaluate mode {request with policy := request.policy.map (fun approved =>
    {approved with
      catalog := some (approved.catalog.getD [(.suffix "inc",.unhandled)])
      default := some (approved.default.getD .raw)})}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.ServedFileRuntime.execute evaluate request history

end SourceServedFile
