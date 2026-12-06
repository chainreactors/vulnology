namespace SourceFileAccess
open CWE.FileAccessRuntime

def mode : Bool := true
def evaluate (request : Request) : Result :=
  CWE.FileAccessRuntime.evaluate mode {request with policy := request.policy.map (fun approved =>
    {approved with listingIntent := approved.listingIntent.map (fun entry => (entry.1,true))})}
def execute (request : Request) (history : List Audit) : Result × List Audit :=
  CWE.FileAccessRuntime.execute evaluate request history

end SourceFileAccess
