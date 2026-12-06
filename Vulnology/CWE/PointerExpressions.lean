import Vulnology.CWE.CalculationCore

/-! Independent contracts for actual pointer expressions. Pointer/allocation
identities bind source operations, not returned labels; allocation identities
include the lifetime instance. Intended units and type-query purpose are
approved independently of the source expression being checked. -/
namespace CWE

structure PointerSizeQuery (Occurrence : Type u) (Pointer : Type v) where
  inScope : Occurrence → Prop
  evaluatesPointerSize : Occurrence → Pointer → Prop
  intendedPointeeSize : Occurrence → Pointer → Prop

structure PointerScaling (Occurrence : Type u) (Pointer : Type v) where
  calculation : Calculation Occurrence (Option Int)
  scaled : Occurrence → Pointer → Int → Nat → Option Int → Prop
  scaledProduced : ∀ occurrence pointer amount stride result,
    scaled occurrence pointer amount stride result → calculation.produced occurrence result
  intendedStride : Occurrence → Pointer → Int → Nat

structure PointerSubtraction (Occurrence : Type u) (Pointer : Type v) (Allocation : Type w) where
  inScope : Occurrence → Prop
  subtracts : Occurrence → Pointer → Pointer → Prop
  determinesSize : Occurrence → Pointer → Pointer → Prop
  allocation : Pointer → Allocation


end CWE
