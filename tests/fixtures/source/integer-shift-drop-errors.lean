namespace SourceIntegerShift
open CWE.IntegerShiftProtocol

def perform (request : Request) (history : List Audit) : Result request × List Audit :=
  let result := repaired request
  (result, match result with | .error _ => history | .executed _ => history ++ [⟨request.occurrence, result.audit⟩])

end SourceIntegerShift
