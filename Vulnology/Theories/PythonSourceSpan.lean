import Vulnology.Theories.PythonSourceLayout
import Vulnology.Theories.SourceByteSpan

namespace PythonSource

/-- Match admitted code and layout up to the next site. A comment may end
at EOF but may not swallow a site that is claimed to follow it. -/
def codeBetween (source : String) (start stop : Nat) (expected : String) : Bool :=
  ((SourceByteSpan.mk start stop).read source).any fun raw => layout raw == (expected, false)

def codeToEnd (source : String) (start : Nat) (expected : String) : Bool :=
  ((SourceByteSpan.mk start source.utf8ByteSize).read source).any fun raw => (layout raw).1 == expected

end PythonSource
