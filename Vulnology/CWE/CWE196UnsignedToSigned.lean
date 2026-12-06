import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.CWE195SignedToUnsigned

/-! CWE-196, Variant. An actual unsigned-to-signed cast yields an unexpected
value when the source cannot be represented in the target primitive. -/
namespace CWE

abbrev UnsignedToSignedError (m : PrimitiveConversion Request) (request : Request) : Prop :=
  IntegerCoercionError m request ∧ (m.sourceType request).signedness = .unsigned ∧
    (m.targetType request).signedness = .signed ∧
      ¬ (m.targetType request).range.Contains (m.numeric.sourceValue request)

theorem unsignedToSigned_implies_integerCoercion
    {m : PrimitiveConversion Request} {request : Request} (h : UnsignedToSignedError m request) :
    IntegerCoercionError m request := h.1

end CWE
