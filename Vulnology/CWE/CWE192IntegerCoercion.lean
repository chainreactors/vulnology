import Vulnology.CWE.NumericNarrowing
import Vulnology.CWE.IntegerCoercion

/-! CWE-192, Variant. An incorrect cast, extension or truncation involving
primitive integers. The catalogue does not settle explicit/implicit casting. -/
namespace CWE

abbrev IntegerCoercionError (m : PrimitiveConversion Request) (request : Request) : Prop :=
  IncorrectNumericConversion m.numeric request

theorem integerCoercionError_implies_numericConversion
    {m : PrimitiveConversion Request} {request : Request} (h : IntegerCoercionError m request) :
    IncorrectNumericConversion m.numeric request := h

end CWE
