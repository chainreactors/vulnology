namespace SourceValues

def handle (input : CWE.ValueHandlingExamples.Input) : Option (List Nat) :=
  match input.values with
  | [⟨⟨slot, _⟩, .data data⟩] =>
    if input.parameter.slot = 7 ∧ slot = 0 ∧ data ≤ 9 then some [data] else none
  | _ => none

end SourceValues
