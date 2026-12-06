namespace SourceNumericRange

open CWE.NumericRangeProtocol

def check (request : Request) : Verdict :=
  let upper := decide (request.value ≤ request.range.upper)
  let lower := decide (request.range.lower ≤ request.value)
  ⟨some upper, some lower, upper⟩

def execute (input : RawInput) (history : List Audit) : Except Failure Verdict × List Audit :=
  let result := if ordered : input.minimum ≤ input.maximum then
    .ok (check ⟨⟨input.minimum, input.maximum, ordered⟩, input.value⟩)
    else .error (.reversedBounds input.minimum input.maximum)
  (result, history ++ [⟨input, result⟩])

end SourceNumericRange
