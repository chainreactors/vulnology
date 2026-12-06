namespace SourceIntegerShift
open CWE.IntegerShiftProtocol

def perform (request : Request) (history : List Audit) : Result request × List Audit :=
  execute wrongValue request history

end SourceIntegerShift
