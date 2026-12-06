import Vulnology.Theories.Material
import Vulnology.CWE.BufferBounds

namespace CWE

/-- Intended range within an independently identified buffer/allocation.
An allowed end sentinel is explicit and does not imply a valid byte access. -/
structure BufferPositionRange where
  start : Int
  extent : Nat
  allowEnd : Bool
  deriving DecidableEq, Lean.FromJson

def BufferPositionRange.Permitted (range : BufferPositionRange) (position : Int) : Prop :=
  BufferPositionValid range.extent (position - range.start) ∨
    range.allowEnd = true ∧ position = range.start + range.extent

instance (range position) : Decidable (BufferPositionRange.Permitted range position) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

end CWE
