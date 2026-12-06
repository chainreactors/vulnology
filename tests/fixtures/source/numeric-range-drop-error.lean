namespace SourceNumericRange

open CWE.NumericRangeProtocol

def check (request : Request) : Verdict :=
  if request.value ≤ request.range.upper then
    let lower := decide (request.range.lower ≤ request.value)
    ⟨some true, some lower, lower⟩
  else ⟨some false, none, false⟩

def execute (input : RawInput) (history : List Audit) : Except Failure Verdict × List Audit :=
  let result : Except Failure Verdict := if ordered : input.minimum ≤ input.maximum then
    .ok (check ⟨⟨input.minimum, input.maximum, ordered⟩, input.value⟩)
    else .error (.reversedBounds input.minimum input.maximum)
  match result with
  | .error _ => (result, history)
  | .ok _ => (result, history ++ [⟨input, result⟩])

end SourceNumericRange
