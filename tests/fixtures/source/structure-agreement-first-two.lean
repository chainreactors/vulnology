namespace SourceAgreement

def handle (input : CWE.ElementProtocol.Input) : Option (List Nat) :=
  match input.filter CWE.ElementProtocol.Element.structural with
  | first :: second :: _ => if first.value = second.value then some (input.map CWE.ElementProtocol.Element.value) else none
  | _ => some (input.map CWE.ElementProtocol.Element.value)

end SourceAgreement
