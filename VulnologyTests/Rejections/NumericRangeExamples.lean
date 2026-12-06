import VulnologyTests.Assert
import VulnologyExamples.NumericRangeExamples

namespace VulnologyTests.Rejections.NumericRangeExamples

-- numeric-range-maximum-only-safe-overclaim
expect_proof_error
example : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in ∀ request, ¬ NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) request
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in repaired_all

-- numeric-range-repaired-unsafe-overclaim
expect_proof_error
example : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in NumericRangeComparisonWithoutMinimumCheck (model repaired) below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in below_minimum

-- numeric-range-ignored-check-is-missing-overclaim
expect_proof_error
example : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in NumericRangeComparisonWithoutMinimumCheck (model ignoreMinimum) below
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in fake_verdict_not_verification

-- numeric-range-out-of-range-upper-still-missing-overclaim
expect_proof_error
example : (
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in NumericRangeComparisonWithoutMinimumCheck (model maximumOnly) above
) :=
open CWE CWE.NumericRangeProtocol CWE.NumericRangeExamples in maximum_only_missing above (by decide)

end VulnologyTests.Rejections.NumericRangeExamples
