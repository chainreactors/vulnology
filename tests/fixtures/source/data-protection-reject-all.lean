namespace SourceDataProtection
open CWE.DataProtectionProtocol

def perform (request : Request) (history : List Audit) : Result request.occurrence request.location × List Audit :=
  execute (fun _ => .error .protectionFailed) request history

end SourceDataProtection
