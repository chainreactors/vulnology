namespace SourceTypes

def handle (input : CWE.ElementTypeExamples.Input) : Option (List Nat) :=
  some (input.map (fun field => field.code - 48))

end SourceTypes
