import VulnologyTests.Assert
import VulnologyExamples.ObjectComparisonExamples

namespace VulnologyTests.Rejections.ObjectComparisonExamples

-- object-comparison-reference-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ¬ ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) copies ⟨.references, false⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in copies_missed

-- object-comparison-interning-missed-overclaim
expect_proof_error
example : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) interned ⟨.references, true⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in copies_missed

-- object-comparison-nonequivalent-missed-overclaim
expect_proof_error
example : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) different ⟨.references, false⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in copies_missed

-- object-comparison-identity-goal-overclaim
expect_proof_error
example : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ComparisonOfReferencesInsteadOfContents (model .identity (.apply .references) copies ⟨.references, false⟩ rfl) ()
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in copies_missed

-- object-comparison-reference-is-content-overclaim
expect_proof_error
example : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in primitive .references copies.left copies.right = primitive .contents copies.left copies.right
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in by decide

-- object-comparison-constant-execution-overclaim
expect_proof_error
example : (
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in ∃ execution, evaluate (.constant true) copies = .compared execution
) :=
open CWE CWE.ObjectComparisonProtocol CWE.ObjectComparisonExamples in by refine ⟨_, rfl⟩

end VulnologyTests.Rejections.ObjectComparisonExamples
