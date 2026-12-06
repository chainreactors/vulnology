namespace SourceIntegerShift
open CWE.IntegerShiftProtocol

def perform (request : Request) (history : List Audit) : Result request × List Audit :=
  let result := repaired request
  (result, [⟨request.occurrence, result.audit⟩])

end SourceIntegerShift
