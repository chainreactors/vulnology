import VulnologyExamples.OperatorApplicationExamples

namespace VulnologyTests.Proofs.OperatorApplicationExamples

theorem operator_all_reference_no_480 : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ environment state request, ¬ IncorrectOperator (model .reference environment state request) ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in reference_no_480

theorem operator_all_reference_no_481 : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ environment state request, ¬ AssignmentInsteadOfComparison (model .reference environment state request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in reference_no_481

theorem operator_all_reference_no_482 : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ environment state request, ¬ ComparisonInsteadOfAssignment (model .reference environment state request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in reference_no_482

theorem operator_all_reference_available : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ environment state request right, request.right = some right → run .reference (some environment) state request = perform environment.intended state right
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in reference_available

theorem operator_all_history_preserved : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ program environment state request, (run program environment state request).1.audit = state.audit
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in run_preserves_history

theorem operator_all_audit_preserved : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ program environment state request, (execute (run program) environment state request).1.audit = state.audit ++ [⟨request.occurrence, outcome (execute (run program) environment state request).2⟩]
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in execute_audit

theorem operator_all_actual_assignment_instead_comparison : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ state request right, request.right = some right → AssignmentInsteadOfComparison (model (.perform .assign) comparison state request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in assignment_instead_of_comparison

theorem operator_all_actual_comparison_instead_assignment : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ state request right, request.right = some right → ComparisonInsteadOfAssignment (model (.perform .equal) assignment state request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in comparison_instead_of_assignment

theorem operator_all_actual_assignment_wrong_logic : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ state request right, request.right = some right → IncorrectOperator (model (.perform .assign) comparison state request) ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in accidental_assignment

theorem operator_all_actual_comparison_wrong_logic : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ state request right, request.right = some right → IncorrectOperator (model (.perform .equal) assignment state request) ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in accidental_comparison

theorem operator_all_actual_inequality_wrong_logic : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ state request right, request.right = some right → IncorrectOperator (model (.perform .notEqual) comparison state request) ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in accidental_inequality

theorem operator_all_nonsecurity_excluded : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ program environment state request, environment.securityRelevant = false → ¬ IncorrectOperator (model program environment state request) ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in nonsecurity_not_480

theorem operator_all_intentional_excluded : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ program environment state request, environment.accidental = false → ¬ IncorrectOperator (model program environment state request) ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in intentional_not_480

theorem operator_all_missing_no_application : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ program environment state request primitive context value, request.right = none → ¬ (model program environment state request).applied () primitive context value
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in missing_not_applied

theorem operator_all_constant_no_application : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ branch environment state request primitive context value, ¬ (model (.constant branch) environment state request).applied () primitive context value
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in constant_not_applied

theorem operator_all_constant_no_480 : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ branch environment state request, ¬ IncorrectOperator (model (.constant branch) environment state request) ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in constant_not_480

theorem operator_all_constant_no_481 : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ branch environment state request, ¬ AssignmentInsteadOfComparison (model (.constant branch) environment state request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in constant_not_481

theorem operator_all_constant_no_482 : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ branch environment state request, ¬ ComparisonInsteadOfAssignment (model (.constant branch) environment state request).toOperatorApplication ()
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in constant_not_482

theorem operator_assignment_real_effects : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in (run (.perform .assign) (some comparison) state request).1.cell = 1 ∧ (run (.perform .assign) (some comparison) state request).1.protectedCount = 6 ∧ (run .reference (some comparison) state request).1.cell = 0 ∧ (run .reference (some comparison) state request).1.protectedCount = 5
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in assignment_actual_effect

theorem operator_comparison_real_effects : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in (run (.perform .equal) (some assignment) state request).1.cell = 0 ∧ (run (.perform .equal) (some assignment) state request).1.protectedCount = 5 ∧ (run .reference (some assignment) state request).1.cell = 1 ∧ (run .reference (some assignment) state request).1.protectedCount = 6
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in comparison_actual_effect

theorem operator_coincident_branch_not_repair : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in AssignmentInsteadOfComparison (model (.perform .assign) comparison { state with cell := 1 } request).toOperatorApplication () ∧ (run (.perform .assign) (some comparison) { state with cell := 1 } request).1.protectedCount = (run .reference (some comparison) { state with cell := 1 } request).1.protectedCount
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in coincident_branch_still_481

theorem operator_coincident_cell_not_repair : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ComparisonInsteadOfAssignment (model (.perform .equal) assignment { state with cell := 1 } request).toOperatorApplication () ∧ (run (.perform .equal) (some assignment) { state with cell := 1 } request).1.cell = (run .reference (some assignment) { state with cell := 1 } request).1.cell
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in coincident_cell_still_482

theorem operator_all_unknown_audited : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ program state request, execute (run program) none state request = ({ state with audit := state.audit ++ [⟨request.occurrence, .error .unknownEnvironment⟩] }, .error .unknownEnvironment)
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in unknown_environment_audited

theorem operator_all_missing_audited : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ environment state request, request.right = none → execute (run .reference) (some environment) state request = ({ state with audit := state.audit ++ [⟨request.occurrence, .error .missingOperand⟩] }, .error .missingOperand)
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in missing_operand_audited

theorem operator_all_actual_operands : (
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in ∀ environment state request primitive right, request.right = some right → (model (.perform primitive) environment state request).applied () primitive (state.cell, right) (evaluate primitive state.cell right).2
) :=
open CWE CWE.OperatorApplicationProtocol CWE.OperatorApplicationExamples in performed

end VulnologyTests.Proofs.OperatorApplicationExamples
