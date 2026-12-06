import Vulnology.CWE.IntegerCoercionSemantics

namespace VulnologyTests.Proofs.IntegerCoercionSemantics

theorem case_192_conversion_implies_681 : (
open CWE in ∀ {Q : Type} {m : PrimitiveConversion Q} {q}, IntegerCoercionError m q → IncorrectNumericConversion m.numeric q
) :=
@CWE.integerCoercionError_implies_numericConversion

theorem case_194_conversion_implies_681 : (
open CWE in ∀ {Q : Type} {m : PrimitiveConversion Q} {q}, UnexpectedSignExtension m q → IncorrectNumericConversion m.numeric q
) :=
fun h => CWE.integerCoercionError_implies_numericConversion (CWE.unexpectedSignExtension_implies_integerCoercion h)

theorem case_195_conversion_implies_681 : (
open CWE in ∀ {Q : Type} {m : PrimitiveConversion Q} {q}, SignedToUnsignedError m q → IncorrectNumericConversion m.numeric q
) :=
fun h => CWE.integerCoercionError_implies_numericConversion (CWE.signedToUnsigned_implies_integerCoercion h)

theorem case_196_conversion_implies_681 : (
open CWE in ∀ {Q : Type} {m : PrimitiveConversion Q} {q}, UnsignedToSignedError m q → IncorrectNumericConversion m.numeric q
) :=
fun h => CWE.integerCoercionError_implies_numericConversion (CWE.unsignedToSigned_implies_integerCoercion h)

end VulnologyTests.Proofs.IntegerCoercionSemantics
