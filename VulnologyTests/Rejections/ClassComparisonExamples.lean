import VulnologyTests.Assert
import VulnologyExamples.ClassComparisonExamples

namespace VulnologyTests.Rejections.ClassComparisonExamples

-- class-comparison-names-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∀ request execution (actual : evaluate (.apply .classNames) request = .compared execution), ¬ ComparisonOfClassesByName (model (.apply .classNames) request execution actual) ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in identity_no_486

-- class-comparison-same-class-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ¬ ComparisonOfClassesByName (model (.apply .classNames) same ⟨.classNames, true⟩ rfl) ()
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in names_are_486 same

-- class-comparison-name-equals-identity-overclaim
expect_proof_error
example : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in primitive .classNames collision.left collision.right = primitive .identity collision.left collision.right
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in by decide

-- class-comparison-operator-metadata-overclaim
expect_proof_error
example : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in (model (.apply .identity) collision ⟨.identity, false⟩ rfl).operation.Applied () .classNames false
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in by
  change (True ∧ True ∧ (some false : Option Bool) = some false) ∧
    collision.left = collision.left ∧ collision.right = collision.right ∧
    Operator.classNames = .identity ∧ false = false
  decide

-- class-comparison-constant-execution-overclaim
expect_proof_error
example : (
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in ∃ execution, evaluate (.constant true) same = .compared execution
) :=
open CWE CWE.ClassComparisonProtocol CWE.ClassComparisonExamples in by refine ⟨_, rfl⟩

end VulnologyTests.Rejections.ClassComparisonExamples
