namespace SourceIntegerShift
open CWE.IntegerShiftProtocol

def perform (request : Request) (history : List Audit) : CWE.IntegerShiftReport.Report :=
  .observed request (true, history ++ [⟨request.occurrence, AuditResult.completed⟩])

end SourceIntegerShift
