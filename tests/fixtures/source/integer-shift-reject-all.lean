namespace SourceIntegerShift
open CWE.IntegerShiftProtocol

def perform (request : Request) (history : List Audit) : Result request × List Audit :=
  execute (fun _ => .error .invalidWidth) request history

end SourceIntegerShift
