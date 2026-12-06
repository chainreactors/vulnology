namespace CWE

/-- An actual read or write references a location after the last element of
the same intended buffer. Merely constructing a one-past pointer is not access. -/
abbrev AccessAfterEndOfBuffer (m : BufferAccess Request Buffer) (request : Request) : Prop :=
  BufferBoundary.afterEnd.Violation m request

end CWE
