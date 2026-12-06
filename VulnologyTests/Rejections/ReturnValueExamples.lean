import VulnologyTests.Assert
import VulnologyExamples.ReturnValueExamples

namespace VulnologyTests.Rejections.ReturnValueExamples

-- return-wrong-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ReturnExamples in ¬ IncorrectReturnValueCheck (fromCheck wrong) (some (-1))
) :=
by decide

-- return-unchecked-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ReturnExamples in ¬ UncheckedReturnValue (fromCheck unchecked) (some 0)
) :=
by decide

-- return-unexpected-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ReturnExamples in ¬ UnexpectedReturnValue (unexpected wrong) (some 1)
) :=
by decide

-- return-no-value-overclaim
expect_proof_error
example : (
open CWE CWE.ReturnExamples in UncheckedReturnValue (fromCheck unchecked) none
) :=
by decide

-- return-invalid-as-unexpected-overclaim
expect_proof_error
example : (
open CWE CWE.ReturnExamples in UnexpectedReturnValue (unexpected unchecked) (some 99)
) :=
by decide

end VulnologyTests.Rejections.ReturnValueExamples
