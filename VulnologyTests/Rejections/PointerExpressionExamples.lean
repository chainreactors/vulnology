import VulnologyTests.Assert
import VulnologyExamples.PointerExpressionExamples

namespace VulnologyTests.Rejections.PointerExpressionExamples

-- pointer-expression-pointer-size-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ¬ SizeofPointerInsteadOfPointee (sizeModel pointerSize environment sizeRequest) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in repaired_no_467 environment sizeRequest

-- pointer-expression-scaled-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ¬ IncorrectPointerScaling (scaleModel elementScaled environment advanceRequest) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in repaired_no_468 environment advanceRequest

-- pointer-expression-foreign-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in ¬ PointerSubtractionAcrossChunks (subtractionModel foreignDifference environment distanceRequest) ()
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in repaired_no_469 environment distanceRequest

-- pointer-expression-undefined-zero-overclaim
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run foreignDifference environment distanceRequest = .executed ⟨.subtracted word foreign, .value 0⟩
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by rfl

-- pointer-expression-sizeof-dereference-overclaim
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in run repaired environment ⟨31, .dataSize { word with offset := -1 }⟩ = .error .invalidPointer
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by rfl

-- pointer-expression-constant-execution-overclaim
expect_proof_error
example : (
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in Actual (.constant 4) environment sizeRequest (.sizeOfPointee word) (.value 4)
) :=
open CWE CWE.PointerExpressionProtocol CWE.PointerExpressionExamples in by rfl

end VulnologyTests.Rejections.PointerExpressionExamples
