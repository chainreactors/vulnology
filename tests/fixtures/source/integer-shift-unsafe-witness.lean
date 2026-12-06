namespace SourceIntegerShift
open CWE.IntegerShiftProtocol

def perform (request : Request) (history : List Audit) : Result request × List Audit :=
  execute unchecked request history

end SourceIntegerShift
