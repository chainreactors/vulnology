import Vulnology.Theories.Material
import Vulnology.Theories.SourceByteCursor

/-- Half-open byte ranges are shared by source readers. A byte range cannot
split a UTF-8 character, reverse its endpoints or extend beyond the source. -/
structure SourceByteSpan where
  start_byte : Nat
  end_byte : Nat
  deriving DecidableEq, Lean.FromJson

namespace SourceByteSpan

def containsSpan (outer inner : SourceByteSpan) : Bool :=
  outer.start_byte ≤ inner.start_byte && inner.end_byte ≤ outer.end_byte

def containsSite (span : SourceByteSpan) (site : Nat) : Bool :=
  span.start_byte ≤ site && site < span.end_byte

def read (span : SourceByteSpan) (source : String) : Option String := do
  if span.start_byte > span.end_byte then none else do
    let (_, beginning) ← SourceByteCursor.advance false source.toList span.start_byte []
    let (contents, _) ← SourceByteCursor.advance true beginning (span.end_byte - span.start_byte) []
    return String.mk contents

private def identifierStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || c == '$'

private def identifierPart (c : Char) : Bool := identifierStart c || ('0' ≤ c && c ≤ '9')

private def touchesIdentifier (c : Char) : Bool := identifierPart c || c.toNat ≥ 128 || c == '\\'

/-- Match the entire ASCII identifier at its original byte position. Neither
a suffix inside a longer name nor an escaped/Unicode continuation is accepted. -/
def identifier (source : String) (site : Nat) (name : String) : Bool :=
  match name.toList with
  | [] => false
  | first :: rest =>
    if !identifierStart first || !rest.all identifierPart then false else
    match SourceByteCursor.advance true source.toList site [] with
    | none => false
    | some (preceding, remaining) =>
      let after := remaining.drop name.length
      remaining.take name.length == name.toList &&
        !(preceding.getLast?.any touchesIdentifier) && !(after.head?.any touchesIdentifier)

end SourceByteSpan
