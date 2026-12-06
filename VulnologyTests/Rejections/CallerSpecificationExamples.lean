import VulnologyTests.Assert
import VulnologyExamples.CallerSpecificationExamples

namespace VulnologyTests.Rejections.CallerSpecificationExamples

-- 573-reject-known-inapplicability-as-violation
expect_proof_error
example : (
open CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some (receipt (some false))) = .ok true
) :=
by set_option maxRecDepth 4096 in rfl

-- 573-reject-unknown-applicability-as-safe
expect_proof_error
example : (
open CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some (receipt none)) = .ok false
) :=
by set_option maxRecDepth 4096 in rfl

-- 573-reject-unknown-applicability-as-violation
expect_proof_error
example : (
open CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some (receipt none)) = .ok true
) :=
by set_option maxRecDepth 4096 in rfl

-- 573-reject-missing-receipt-as-safe
expect_proof_error
example : (
open CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input none = .ok false
) :=
by set_option maxRecDepth 4096 in rfl

-- 573-reject-another-standard-as-safe
expect_proof_error
example : (
open CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some { (receipt (some true)) with standard := { standard with version := "other" } }) = .ok false
) :=
by set_option maxRecDepth 4096 in rfl

-- 573-reject-deviation-as-safe
expect_proof_error
example : (
open CWE.CallerSpecification.Source CWE.CallerSpecificationExamples in assess report input (some (receipt (some true))) = .ok false
) :=
by set_option maxRecDepth 4096 in rfl

end VulnologyTests.Rejections.CallerSpecificationExamples
