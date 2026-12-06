import VulnologyTests.Assert
import VulnologyExamples.ComparisonExamples

namespace VulnologyTests.Rejections.ComparisonExamples

-- comparison-missing-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonWithMissingFactors (model missingTenant request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in repaired_no_1023

-- comparison-wrong-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonUsingWrongFactors (model wrongDisplay request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in repaired_no_1025

-- comparison-repaired-missing-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ComparisonWithMissingFactors (model repaired request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_all

-- comparison-display-identity-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in (run wrongDisplay sameDisplay).verdict = true ↔ IdentityEqual sameDisplay.left sameDisplay.right
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in by
  change (run wrongDisplay sameDisplay).verdict = true ↔ IdentityEqual sameDisplay.left sameDisplay.right
  unfold IdentityEqual
  decide

-- comparison-erasure-missing-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ComparisonWithMissingFactors (model eraseReport same) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_all same

-- comparison-erasure-incorrect-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in IncorrectComparison (model eraseReport same).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_relevant_697 same rfl

-- comparison-unused-report-wrong-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ComparisonUsingWrongFactors (model unrelatedDisplayReport same) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in wrong_all same

-- comparison-constant-comparison-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∃ evaluated, (model constantWithReadReport same).comparison.Performed () evaluated
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in by
  exact ⟨evaluate constantWithReadReport.expression same, trivial, by change false = true; decide, rfl⟩

-- comparison-constant-missing-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ComparisonWithMissingFactors (model constantWithReadReport same) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_all same

-- comparison-constant-wrong-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ComparisonUsingWrongFactors (model constantWithReadReport same) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in wrong_all same

-- comparison-constant-incorrect-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in IncorrectComparison (model constantWithReadReport same).comparison ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_relevant_697 same rfl

-- comparison-empty-selection-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ∀ request, ¬ ComparisonWithMissingFactors (model noFactors request) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in repaired_no_1023

-- comparison-alias-missing-overclaim
expect_proof_error
example : (
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in ComparisonWithMissingFactors (model viaAlias same) ()
) :=
open CWE CWE.ComparisonProtocol CWE.ComparisonExamples in missing_all same

end VulnologyTests.Rejections.ComparisonExamples
