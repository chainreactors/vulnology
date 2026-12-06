import Vulnology.CWE.IntegerRange
import Vulnology.CWE.CalculationCore
import Vulnology.CWE.CWE369DivideByZero

/-! The host approves calculation scope, actual results, intended result policy
and subsequent uses of the same result. Mathematical values do not silently
stand in for machine-language semantics or undefined behavior. -/
namespace CWE

universe u v

structure IntegerCalculation (Request : Type u) where
  calculation : Calculation Request (Option Int)
  representation : Request → IntegerRange
  exact : Request → Int
  producedRepresentable : ∀ request value, calculation.produced request (some value) →
    (representation request).Contains value

abbrev IntegerCalculation.reindex (m : IntegerCalculation Request) (project : Other → Request) :
    IntegerCalculation Other where
  calculation := m.calculation.reindex project
  representation := fun request => m.representation (project request)
  exact := fun request => m.exact (project request)
  producedRepresentable := fun request => m.producedRepresentable (project request)

structure IntegerSubtraction (Request : Type u) where
  integer : IntegerCalculation Request
  left : Request → Int
  right : Request → Int
  exactSubtraction : ∀ request, integer.exact request = left request - right request

structure NumericConversion (Request : Type u) (Value : Type v) where
  calculation : Calculation Request Value
  sourceValue : Request → Value
  sourceBits : Request → Nat
  targetBits : Request → Nat
  preservesData : Request → Value → Prop

structure BoundCalculation (Request : Type u) where
  calculation : Calculation Request Int
  expected : Request → Int
  correctBound : ∀ request value, calculation.correct request value ↔ value = expected request

end CWE
