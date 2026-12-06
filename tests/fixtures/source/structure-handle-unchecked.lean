namespace SourceStructures

def handle (input : CWE.ElementProtocol.Input) : Option (List Nat) :=
  some (input.map CWE.ElementProtocol.Element.value)

end SourceStructures
