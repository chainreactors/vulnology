namespace SourceIntegerShift
open CWE.IntegerShiftProtocol

def perform (request : Request) (history : List Audit) : Result request × List Audit :=
  let result := match readOperand request with
    | .error reason => .error reason
    | .ok operand =>
      if valid : ValidCount request then .executed ⟨operand, .value (definedValue request valid)⟩
      else if request.amount < 0 then .error .negativeShift else .error .overWidthShift
  (result, history ++ [⟨request.occurrence, result.audit⟩])

end SourceIntegerShift
