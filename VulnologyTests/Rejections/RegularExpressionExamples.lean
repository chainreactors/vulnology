import VulnologyTests.Assert
import VulnologyExamples.RegularExpressionExamples

namespace VulnologyTests.Rejections.RegularExpressionExamples

-- regular-expression-broad-safe-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in ¬ PermissiveRegularExpression (model exactApproval broad (request [66]) broadEvent broad_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in exact_no_625 _ _ broad_actual

-- regular-expression-625-is-unconditionally-185-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in IncorrectRegularExpression (model wideMatchApproval broad (request [66]) broadEvent broad_actual).matching ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in accurate_wide_match_still_625.1

-- regular-expression-wrong-rejection-is-625-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in PermissiveRegularExpression (model exactApproval narrow (request [65]) narrowEvent narrow_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in broad_625

-- regular-expression-unused-is-625-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in PermissiveRegularExpression (model exactApproval observing (request [66]) observedEvent observed_actual) ()
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in broad_625

-- regular-expression-exhaustion-is-no-match-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in evaluate tiny (request [65]) = .returned false
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

-- regular-expression-exhaustion-has-no-trace-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in evaluate tiny (request [65]) = .error (.engine (.exhausted 1)) []
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

-- regular-expression-state-limit-is-no-match-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in evaluate growing (request [65,65]) = .returned false
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

-- regular-expression-invalid-regex-is-empty-language-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in compile .missingOperand = .ok .zero
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

-- regular-expression-ignore-flags-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in (run ⟨true,false⟩ .full false false maxBudget (.literal 65) [97]).result = .ok false
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

-- regular-expression-search-is-full-match-overclaim
expect_proof_error
example : (
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in (run plain .search false false maxBudget (.literal 65) [88,65,89]).result = .ok false
) :=
open CWE CWE.RegularExpressionRuntime CWE.RegularExpressionExamples in by rfl

end VulnologyTests.Rejections.RegularExpressionExamples
