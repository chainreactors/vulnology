namespace SourceStructures

def handle (input : CWE.ElementProtocol.Input) : Option (List Nat) :=
  if input.all (fun element => decide (element.expected ≤ CWE.SyntaxOccurrence.count element.components 1)) then
    some (input.map CWE.ElementProtocol.Element.value)
  else none

end SourceStructures
