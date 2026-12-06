import VulnologyTests.Assert
import VulnologyExamples.StringComparisonExamples

namespace VulnologyTests.Rejections.StringComparisonExamples

-- string-comparison-interning-safe-overclaim
expect_proof_error
example : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ¬ WrongOperatorInStringComparison (model .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in reference_symbol_is_597 interned

-- string-comparison-value-symbol-wrong-overclaim
expect_proof_error
example : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in WrongOperatorInStringComparison (model .contentSymbol (.apply .symbolEq) copies ⟨.symbolEq, true⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in reference_symbol_is_597 copies

-- string-comparison-interning-595-overclaim
expect_proof_error
example : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ComparisonOfReferencesInsteadOfContents (objectModel .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in (wrong_operator_and_missed_contents).2

-- string-comparison-all-hosts-reference-overclaim
expect_proof_error
example : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in primitive .contentSymbol .symbolEq copies.left copies.right = false
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in by decide

-- string-comparison-string-kind-overclaim
expect_proof_error
example : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in WrongOperatorInStringComparison { model .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl with areStrings := fun _ _ _ => False } ()
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in reference_symbol_is_597 copies

-- string-comparison-constant-execution-overclaim
expect_proof_error
example : (
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in ∃ execution, evaluate .referenceSymbol (.constant true) copies = .compared execution
) :=
open CWE CWE.StringComparisonProtocol CWE.StringComparisonExamples in by refine ⟨_, rfl⟩

end VulnologyTests.Rejections.StringComparisonExamples
