namespace SourcePhysicalLines

inductive Error where
  | unsupportedSeparator (line : Nat)
  | oversizedSource (byteCount : Nat)
  deriving DecidableEq

abbrev Line := List Char

def horizontalSpace (c : Char) : Bool := c == ' ' || c == '\t'

private def splitLines (remaining : List Char) (line : Nat) (current : Line) (complete : List Line) :
    Except Error (List Line) :=
  match remaining with
  | [] => pure (if current.isEmpty then complete.reverse else (current.reverse :: complete).reverse)
  | '\r' :: '\n' :: rest | '\n' :: rest => splitLines rest (line + 1) [] (current.reverse :: complete)
  | '\r' :: _ | '\u2028' :: _ | '\u2029' :: _ => throw (.unsupportedSeparator line)
  | c :: rest => splitLines rest line (c :: current) complete

def physicalLines (text : String) : Except Error (List Line) := do
  let size := text.utf8ByteSize
  if size > 16384 then throw (.oversizedSource size)
  splitLines text.toList 1 [] []

end SourcePhysicalLines
