import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.CWE196UnsignedToSigned

/-! CWE-194, Variant. Actual widening fills high bits from the source sign bit
and the resulting value violates the conversion policy. Correct signed widening
is not an error; target signedness and decoding remain explicit. -/
namespace CWE

abbrev UnexpectedSignExtension (m : PrimitiveConversion Request) (request : Request) : Prop :=
  m.numeric.calculation.inScope request ∧
    (m.sourceType request).bits < (m.targetType request).bits ∧
      (m.sourceType request).highBitSet (m.numeric.sourceValue request) ∧
        ∃ result, m.numeric.calculation.produced request result ∧
          result = signExtendedValue (m.sourceType request) (m.targetType request)
            (m.numeric.sourceValue request) ∧ ¬ m.numeric.calculation.correct request result

theorem unexpectedSignExtension_implies_integerCoercion
    {m : PrimitiveConversion Request} {request : Request} (h : UnexpectedSignExtension m request) :
    IntegerCoercionError m request := by
  rcases h.2.2.2 with ⟨result, produced, _, wrong⟩
  exact ⟨h.1, result, produced, wrong⟩

end CWE
