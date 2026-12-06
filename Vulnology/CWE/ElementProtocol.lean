import Vulnology.CWE.OccurrenceRule

/-! Shared executable structural-element data, without completeness or
consistency policy. Physical component positions use the shared occurrence type. -/
namespace CWE.ElementProtocol

structure Element where
  identity : Nat
  structural : Bool
  components : List SyntaxOccurrence
  expected : Nat
  value : Nat
  deriving DecidableEq

abbrev Input := List Element

def values (input : Input) : List Nat := input.map Element.value

end CWE.ElementProtocol
