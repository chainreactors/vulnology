import Vulnology.CWE.BufferBounds
import Vulnology.CWE.BufferBoundaries

namespace CWE

/-- An actual read or write references a location before the beginning of
the same intended buffer. The position may originate from an index or pointer. -/
abbrev AccessBeforeStartOfBuffer (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  BufferBoundary.beforeStart.Violation m request

end CWE
