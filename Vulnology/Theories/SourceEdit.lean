import Vulnology.Theories.Material

namespace CWE.SourceEdit

structure Span where
  start_byte : Nat
  end_byte : Nat
  deriving Lean.FromJson, DecidableEq

/-- A concrete decomposition is a proof witness, not a trusted substring.
Reconstruction and UTF-8 lengths independently bind it to the complete input. -/
structure Slice where
  leading : String
  selected : String
  trailing : String

/-- Preserve line endings and replace each other UTF-8 byte with a space. -/
def blank (text : String) : String :=
  String.mk (text.toList.flatMap fun char =>
    if char = '\n' ∨ char = '\r' then [char] else List.replicate char.utf8Size ' ')

def Slice.matches (slice : Slice) (span : Span) (before after : String) : Prop :=
  slice.selected ≠ "" ∧
    before = slice.leading ++ slice.selected ++ slice.trailing ∧
    after = slice.leading ++ blank slice.selected ++ slice.trailing ∧
    slice.leading.utf8ByteSize = span.start_byte ∧
    (slice.leading ++ slice.selected).utf8ByteSize = span.end_byte

instance (slice : Slice) (span : Span) (before after : String) : Decidable (slice.matches span before after) := by
  unfold Slice.matches
  infer_instance

/-- Whitespace removal preserves UTF-8 byte coordinates and line boundaries.
Only an independently extracted whole statement span may justify deletion. -/
def Span.blanks (span : Span) (before after : String) : Prop :=
  ∃ slice : Slice, slice.matches span before after

end CWE.SourceEdit
