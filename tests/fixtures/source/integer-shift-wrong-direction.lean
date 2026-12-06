namespace SourceIntegerShift
open CWE.IntegerShiftProtocol

def perform (request : Request) (history : List Audit) : CWE.IntegerShiftReport.Report :=
  let actual := { request with direction := .right }
  .executed actual (execute repaired actual history)

end SourceIntegerShift
