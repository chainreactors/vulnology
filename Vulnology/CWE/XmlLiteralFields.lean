namespace CWE.XMLConstruction.Fields

inductive Slot where | text | attribute
  deriving DecidableEq

def encodeChar (slot : Slot) (c : Char) : List Char :=
  if c = '&' then "&amp;".toList else if c = '<' then "&lt;".toList else
  if c = '>' then "&gt;".toList else if slot = .attribute ∧ c = '"' then "&quot;".toList else [c]

def encode (slot : Slot) (cs : List Char) : List Char := cs.flatMap (encodeChar slot)

def wire (caption tone : String) : String :=
  "<card tone=\"" ++ String.mk (encode .attribute tone.toList) ++ "\">" ++
    String.mk (encode .text caption.toList) ++ "</card>"

end CWE.XMLConstruction.Fields
