import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.CWE192IntegerCoercion

/-! CWE-195, Variant. An actual signed-to-unsigned cast cannot preserve the
source value in the target representation and produces an unexpected value. -/
namespace CWE

abbrev SignedToUnsignedError (m : PrimitiveConversion Request) (request : Request) : Prop :=
  IntegerCoercionError m request ∧ (m.sourceType request).signedness = .signed ∧
    (m.targetType request).signedness = .unsigned ∧
      ¬ (m.targetType request).range.Contains (m.numeric.sourceValue request)

theorem signedToUnsigned_implies_integerCoercion
    {m : PrimitiveConversion Request} {request : Request} (h : SignedToUnsignedError m request) :
    IntegerCoercionError m request := h.1

end CWE
