import Vulnology.Theories.SourceByteSpan

namespace SourceByteSpan

/-- The half-open span covers exactly the bytes between a pair of braces.
The admitting AST parser owns the fact that these delimit a block. -/
def bracedBody (span : SourceByteSpan) (source : String) : Bool :=
  span.start_byte != 0 && span.start_byte ≤ span.end_byte &&
    (SourceByteSpan.mk (span.start_byte - 1) span.start_byte).read source == some "{" &&
    (SourceByteSpan.mk span.end_byte (span.end_byte + 1)).read source == some "}"

end SourceByteSpan
