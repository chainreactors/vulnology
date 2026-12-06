import VulnologyTests.Assert
import VulnologyExamples.ValidationExamples

namespace VulnologyTests.Rejections.ValidationExamples

-- quantity-check-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ¬ ImproperQuantityValidation (quantity oversizedCheck) 11
) :=
CWE.ValidationExamples.quantity_fixed 11

-- index-other-target-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperIndexValidation (indices otherTargetCheck) input
) :=
CWE.ValidationExamples.indices_fixed

-- index-lower-bound-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperIndexValidation (indices missingLowerBound) input
) :=
CWE.ValidationExamples.indices_fixed

-- syntax-check-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperSyntaxValidation (grammar (fun _ => some true)) input
) :=
CWE.ValidationExamples.syntax_fixed

-- type-label-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperTypeValidation (types claimedTypeCheck) input
) :=
CWE.ValidationExamples.types_fixed

-- consistency-quantity-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperConsistencyValidation (consistency quantityOnlyCheck) input
) :=
CWE.ValidationExamples.consistency_fixed

-- equivalence-spelling-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperEquivalenceValidation (aliases spellingCheck) input
) :=
CWE.ValidationExamples.aliases_fixed

-- validation-missing-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ¬ ImproperQuantityValidation (quantity (fun _ => none)) 5
) :=
CWE.ValidationExamples.quantity_fixed 5

-- validation-false-rejection-overclaim
expect_proof_error
example : (
open CWE CWE.ValidationExamples in ¬ ImproperQuantityValidation (quantity (fun _ => some false)) 5
) :=
CWE.ValidationExamples.quantity_fixed 5

end VulnologyTests.Rejections.ValidationExamples
