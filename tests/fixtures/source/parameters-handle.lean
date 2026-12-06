namespace SourceParameters

def handle (input : CWE.ParameterHandlingExamples.Input) : Option (List Nat) :=
  match input with
  | [group] => if group.parameter.slot = 7 then some [7] else none
  | _ => none

end SourceParameters
