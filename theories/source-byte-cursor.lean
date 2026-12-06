namespace SourceByteCursor

/-- Advance over exactly the requested number of UTF-8 bytes. Return the
remaining characters and, when requested, a copy of the consumed characters.
Offsets that split a character or pass the end are not valid. -/
def advance (retain : Bool) : List Char → Nat → List Char → Option (List Char × List Char)
  | chars, 0, taken => some (taken.reverse, chars)
  | [], _ + 1, _ => none
  | char :: tail, count + 1, taken =>
      if char.utf8Size > count + 1 then none else
        advance retain tail (count + 1 - char.utf8Size) (if retain then char :: taken else taken)

end SourceByteCursor
