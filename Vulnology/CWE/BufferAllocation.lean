import Vulnology.CWE.Calculation
import Vulnology.CWE.CWE682IncorrectCalculation
import Vulnology.CWE.IntegerEvaluation
import Vulnology.CWE.CWE190IntegerOverflow
import Vulnology.CWE.CWE191IntegerUnderflow
import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.CWE193OffByOne
import Vulnology.CWE.BufferAccessRules
import Vulnology.CWE.CWE131BufferSize

/-! Allocation sizing and its data flow are separate from bare arithmetic and
access events. Buffer identity is fixed by the same request's actual target. -/
namespace CWE

universe u v

structure OverflowAllocation (Request : Type u) (Buffer : Type v) where
  integer : IntegerCalculation Request
  access : BufferAccess Request Buffer
  target : Request → Buffer
  needed : Request → Nat
  extentFromResult : Request → Int → Nat
  allocates : Request → Int → Nat → Prop
  allocationFollowsResult : ∀ request amount size, allocates request amount size →
    size = extentFromResult request amount
  allocationConsumes : ∀ request amount size, allocates request amount size →
    integer.calculation.consumed request (some amount) .resourceManagement

abbrev OverflowAllocation.allocatedSize (m : OverflowAllocation Request Buffer)
    (request : Request) (size : Nat) : Prop :=
  ∃ amount, m.integer.calculation.produced request (some amount) ∧ m.allocates request amount size

abbrev OverflowAllocation.sizing (m : OverflowAllocation Request Buffer) :
    BufferSizeCalculation Request Buffer where
  calculation := {
    inScope := m.integer.calculation.inScope
    produced := fun request amount => ∃ size, m.allocatedSize request size ∧ amount = (size : Int)
    correct := fun request amount => (m.needed request : Int) ≤ amount
    consumed := fun request amount use => use = .resourceManagement ∧
      ∃ size, m.allocatedSize request size ∧ amount = (size : Int) }
  target := m.target
  needed := m.needed
  forAllocation := fun request buffer amount => buffer = m.target request ∧
    ∃ size, m.allocatedSize request size ∧ amount = (size : Int)
  correctSufficient := fun _ _ sufficient => sufficient

end CWE
