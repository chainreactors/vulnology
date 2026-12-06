namespace SourceAgreement

def handle (input : CWE.ElementProtocol.Input) : Option (List Nat) :=
  let group := input.filter CWE.ElementProtocol.Element.structural
  if group.all (fun left => group.all (fun right => decide (left.value = right.value))) then
    some (input.map CWE.ElementProtocol.Element.value)
  else none

end SourceAgreement
