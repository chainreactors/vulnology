import Vulnology.CWE.BufferBounds
import Vulnology.CWE.CWE786AccessBeforeBuffer

namespace CWE

/-- An actual read or write references a location after the last element of
the same intended buffer. Merely constructing a one-past pointer is not access. -/
abbrev AccessAfterEndOfBuffer (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  BufferBoundary.afterEnd.Violation m request

end CWE
