import Vulnology.CWE.NumericNarrowing

/-! Finite primitive representations and actual integer conversion results.
Width/signedness and source values come from the same approved conversion;
numeric policies remain independent of the implementation's bit operations. -/
namespace CWE

universe u

inductive IntegerSignedness where
  | signed
  | unsigned
  deriving DecidableEq

structure IntegerPrimitive where
  bits : Nat
  positiveWidth : 0 < bits
  signedness : IntegerSignedness

def IntegerPrimitive.modulus (primitive : IntegerPrimitive) : Int := 2 ^ primitive.bits

def IntegerPrimitive.range (primitive : IntegerPrimitive) : IntegerRange :=
  match primitive.signedness with
  | .unsigned => ⟨0, 2 ^ primitive.bits - 1, by
      have := Int.pow_pos (m := primitive.bits) (by decide : 0 < (2 : Int))
      omega⟩
  | .signed => ⟨-(2 ^ (primitive.bits - 1)), 2 ^ (primitive.bits - 1) - 1, by
      have := Int.pow_pos (m := primitive.bits - 1) (by decide : 0 < (2 : Int))
      omega⟩

def IntegerPrimitive.unsignedBits (primitive : IntegerPrimitive) (value : Int) : Int :=
  value % primitive.modulus

theorem IntegerPrimitive.unsignedBits_bounded (primitive : IntegerPrimitive) (value : Int) :
    0 ≤ primitive.unsignedBits value ∧ primitive.unsignedBits value < primitive.modulus := by
  have positive : 0 < primitive.modulus := Int.pow_pos (by decide : 0 < (2 : Int))
  exact ⟨Int.emod_nonneg value (by omega), Int.emod_lt_of_pos value positive⟩

def IntegerPrimitive.highBitSet (primitive : IntegerPrimitive) (value : Int) : Prop :=
  2 ^ (primitive.bits - 1) ≤ primitive.unsignedBits value

def signExtendedValue (source target : IntegerPrimitive) (value : Int) : Int :=
  target.range.wrap
    (if source.unsignedBits value < 2 ^ (source.bits - 1) then source.unsignedBits value
     else source.unsignedBits value + target.modulus - source.modulus)

structure PrimitiveConversion (Request : Type u) where
  numeric : NumericConversion Request Int
  sourceType : Request → IntegerPrimitive
  targetType : Request → IntegerPrimitive
  sourceWidth : ∀ request, numeric.sourceBits request = (sourceType request).bits
  targetWidth : ∀ request, numeric.targetBits request = (targetType request).bits
  sourceRepresentable : ∀ request, numeric.calculation.inScope request →
    (sourceType request).range.Contains (numeric.sourceValue request)
  targetRepresentable : ∀ request result, numeric.calculation.produced request result →
    (targetType request).range.Contains result

end CWE
