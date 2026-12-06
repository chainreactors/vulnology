namespace SourceTypes

def handle (input : CWE.ElementTypeExamples.Input) : Option (List Nat) :=
  if input.all (fun field => decide (48 ≤ field.code ∧ field.code ≤ 57)) then
    some (input.map (fun field => field.code - 48))
  else none

end SourceTypes
