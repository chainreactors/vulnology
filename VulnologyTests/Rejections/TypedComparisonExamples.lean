import VulnologyTests.Assert
import VulnologyExamples.TypedComparisonExamples

namespace VulnologyTests.Rejections.TypedComparisonExamples

-- typed-comparison-incompatible-safety-overclaim
expect_proof_error
example : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ¬ ComparisonOfIncompatibleTypes (model .direct textInteger (primitive textInteger.left textInteger.right) rfl) ()
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in cross_numeric_safe

-- typed-comparison-cross-compatible-defect-overclaim
expect_proof_error
example : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in ComparisonOfIncompatibleTypes (model .direct crossNumeric (primitive crossNumeric.left crossNumeric.right) rfl) ()
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in actual_text_integer

-- typed-comparison-constant-execution-overclaim
expect_proof_error
example : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run (.constant true) textInteger = .compared (primitive textInteger.left textInteger.right)
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by rfl

-- typed-comparison-parse-default-overclaim
expect_proof_error
example : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .normalizeIntegers badText = .compared (primitive (.integer 0) (.integer 42))
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by rfl

-- typed-comparison-deny-all-availability-overclaim
expect_proof_error
example : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in Supported .rejectAll
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in checked_supported

-- typed-comparison-unreliable-is-false-overclaim
expect_proof_error
example : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in run .direct textInteger = .compared ⟨.text "42", .integer 42, .value false⟩
) :=
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in by rfl

end VulnologyTests.Rejections.TypedComparisonExamples
