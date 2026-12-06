import VulnologyExamples.BooleanExpressionExamples

namespace VulnologyTests.Proofs.BooleanExpressionExamples

theorem boolean_expression_tautology_all_inputs_571 : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysTrue (model approved tautology) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in tautology_is_571

theorem boolean_expression_contradiction_all_inputs_570 : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysFalse (model approved contradiction) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in contradiction_is_570

theorem boolean_expression_same_expression_all_actual_true_results : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ input, evaluate approved tautology ⟨51,some input⟩ = .computed ⟨trueExpression,input,true⟩
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in true_expression_available

theorem boolean_expression_same_expression_all_actual_false_results : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ input, evaluate approved contradiction ⟨51,some input⟩ = .computed ⟨falseExpression,input,false⟩
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in false_expression_available

theorem boolean_expression_tautology_not_always_false : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ¬ ExpressionAlwaysFalse (model approved tautology) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in tautology_no_570

theorem boolean_expression_contradiction_not_always_true : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ¬ ExpressionAlwaysTrue (model approved contradiction) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in contradiction_no_571

theorem boolean_expression_varying_not_always_true : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ¬ ExpressionAlwaysTrue (model approved varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in varying_no_571

theorem boolean_expression_varying_not_always_false : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ¬ ExpressionAlwaysFalse (model approved varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in varying_no_570

theorem boolean_expression_literal_true_is_real_expression : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysTrue (model approved literalTrue) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in literal_true_is_571

theorem boolean_expression_literal_false_is_real_expression : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysFalse (model approved literalFalse) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in literal_false_is_570

theorem boolean_expression_nonempty_zero_domain_true : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysTrue (model zeros varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in zero_domain_is_571

theorem boolean_expression_nonempty_positive_domain_false : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ExpressionAlwaysFalse (model positives varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in positive_domain_is_570

theorem boolean_expression_empty_domain_not_universal_true_or_false : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ program value, ¬ ExpressionAlwaysEvaluatesTo (model emptyDomain program) () value
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in empty_no_always

theorem boolean_expression_return_constant_is_not_expression_evaluation : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ value result, ¬ ExpressionAlwaysEvaluatesTo (model approved (.constant value)) () result
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in constant_return_no_always

theorem boolean_expression_rejection_is_not_expression_evaluation : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ value, ¬ ExpressionAlwaysEvaluatesTo (model approved .reject) () value
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in rejected_no_always

theorem boolean_expression_unknown_source_is_not_expression_value : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ value, ¬ ExpressionAlwaysEvaluatesTo (model approved (.expression none)) () value
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in missing_source_no_always

theorem boolean_expression_same_source_true_and_false_exclusive : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ environment program, ¬ (ExpressionAlwaysTrue (model environment program) () ∧ ExpressionAlwaysFalse (model environment program) ())
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in both_constant_properties_impossible

theorem boolean_expression_single_current_true_does_not_establish_571 : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate approved varying atZero = .computed ⟨zeroExpression,0,true⟩ ∧ ¬ ExpressionAlwaysTrue (model approved varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ⟨rfl,varying_no_571⟩

theorem boolean_expression_single_current_false_does_not_establish_570 : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate approved varying atOne = .computed ⟨zeroExpression,1,false⟩ ∧ ¬ ExpressionAlwaysFalse (model approved varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ⟨rfl,varying_no_570⟩

theorem boolean_expression_forged_true_report_is_not_universal_evaluation : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (present (.forge true) (evaluate approved varying atOne)).reportedValue = some true ∧ ¬ ExpressionAlwaysTrue (model approved varying) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ⟨rfl,varying_no_571⟩

theorem boolean_expression_erased_report_does_not_hide_real_contradiction : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (present .erase (evaluate approved contradiction atOne)).reportedValue = none ∧ ExpressionAlwaysFalse (model approved contradiction) ()
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ⟨rfl,contradiction_is_570⟩

theorem boolean_expression_arbitrary_legal_expression_availability : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ environment program expression, sourceParse program = .ok expression → ∀ input, admitted environment.domain input = true → evaluate environment program ⟨1,some input⟩ = .computed ⟨expression,input,denote expression input⟩
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in expression_available

theorem boolean_expression_one_failed_domain_input_excludes_universal : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ value, ¬ ExpressionAlwaysEvaluatesTo failingModel () value
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in one_failed_input_no_always

theorem boolean_expression_append_only_complete_audit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in ∀ operation request history, (execute operation request history).2 = history ++ [⟨request.occurrence,summary (operation request)⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in execute_audit

theorem boolean_expression_missing_source_explicit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate approved (.expression none) (atZero) = .error .missingSource
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_missing_source_audited : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (execute (fun request => present .exact (evaluate approved (.expression none) request)) (atZero) [oldAudit]).2 = [oldAudit,⟨(atZero : Request).occurrence,.error .missingSource⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_missing_operand_explicit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate approved (.expression (some (.equal none (some .input)))) (atZero) = .error .missingOperand
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_missing_operand_audited : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (execute (fun request => present .exact (evaluate approved (.expression (some (.equal none (some .input)))) request)) (atZero) [oldAudit]).2 = [oldAudit,⟨(atZero : Request).occurrence,.error .missingOperand⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_unknown_expression_explicit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate approved (.expression (some .unknown)) (atZero) = .error .unsupportedExpression
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_unknown_expression_audited : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (execute (fun request => present .exact (evaluate approved (.expression (some .unknown)) request)) (atZero) [oldAudit]).2 = [oldAudit,⟨(atZero : Request).occurrence,.error .unsupportedExpression⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_nested_unknown_explicit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate approved (.expression (some (.both (.literal false) .unknown))) (atZero) = .error .unsupportedExpression
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_nested_unknown_audited : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (execute (fun request => present .exact (evaluate approved (.expression (some (.both (.literal false) .unknown))) request)) (atZero) [oldAudit]).2 = [oldAudit,⟨(atZero : Request).occurrence,.error .unsupportedExpression⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_missing_input_explicit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate approved (varying) (⟨51,none⟩) = .error .missingInput
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_missing_input_audited : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (execute (fun request => present .exact (evaluate approved (varying) request)) (⟨51,none⟩) [oldAudit]).2 = [oldAudit,⟨(⟨51,none⟩ : Request).occurrence,.error .missingInput⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_unapproved_input_explicit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate zeros (varying) (atOne) = .error .unapprovedInput
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_unapproved_input_audited : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (execute (fun request => present .exact (evaluate zeros (varying) request)) (atOne) [oldAudit]).2 = [oldAudit,⟨(atOne : Request).occurrence,.error .unapprovedInput⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_empty_domain_input_explicit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate emptyDomain (tautology) (atZero) = .error .unapprovedInput
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_empty_domain_input_audited : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (execute (fun request => present .exact (evaluate emptyDomain (tautology) request)) (atZero) [oldAudit]).2 = [oldAudit,⟨(atZero : Request).occurrence,.error .unapprovedInput⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_denied_explicit : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in evaluate approved (.reject) (atZero) = .error .denied
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

theorem boolean_expression_denied_audited : (
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in (execute (fun request => present .exact (evaluate approved (.reject) request)) (atZero) [oldAudit]).2 = [oldAudit,⟨(atZero : Request).occurrence,.error .denied⟩]
) :=
open CWE CWE.BooleanExpressionProtocol CWE.BooleanExpressionExamples in by rfl

end VulnologyTests.Proofs.BooleanExpressionExamples
