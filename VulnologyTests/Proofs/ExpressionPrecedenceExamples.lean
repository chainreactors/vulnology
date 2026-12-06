import VulnologyExamples.ExpressionPrecedenceExamples

namespace VulnologyTests.Proofs.ExpressionPrecedenceExamples

theorem expression_precedence_repaired_no_783 : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ request event (actual : evaluate approvedParser approved repaired request = .computed event), ¬ OperatorPrecedenceLogicError (model approvedParser approved repaired request event actual) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in repaired_no_783

theorem expression_precedence_implicit_precedence_actual_783 : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ request event (actual : evaluate approvedParser approved mistaken request = .computed event), OperatorPrecedenceLogicError (model approvedParser approved mistaken request event actual) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in mistaken_is_783

theorem expression_precedence_coincidental_current_value : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in OperatorPrecedenceLogicError (model approvedParser approved mistaken coincidental coincidentalEvent rfl) () ∧ (calculation approvedParser approved mistaken coincidental coincidentalEvent rfl).correct () coincidentalEvent.value
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in current_coincidence_still_783

theorem expression_precedence_actual_denotation_difference : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved mistaken differing = .computed differingEvent ∧ differingEvent.value ≠ denote intended differingEvent.context
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in actual_logic_difference

theorem expression_precedence_algebraic_tree_difference_not_logic : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in sumLeft ≠ sumRight ∧ ∀ context, denote sumLeft context = denote sumRight context
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in algebraically_equal_trees

theorem expression_precedence_algebraic_equivalence_no_783 : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ request event (actual : evaluate approvedParser sums (.expression (some sumTokens)) request = .computed event), ¬ OperatorPrecedenceLogicError (model approvedParser sums (.expression (some sumTokens)) request event actual) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in sums_no_783

theorem expression_precedence_current_path_not_universally_wrong : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ¬ AlwaysIncorrectControlFlowImplementation pathModel
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in coincidental_path_not_670

theorem expression_precedence_approved_input_domain : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ request event (actual : evaluate approvedParser zeros mistaken request = .computed event), ¬ OperatorPrecedenceLogicError (model approvedParser zeros mistaken request event actual) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in zero_domain_no_783

theorem expression_precedence_legal_availability : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ context, evaluate approvedParser approved repaired ⟨1,some context.a,some context.b,some context.c⟩ = .computed ⟨⟨intended,false⟩,context,denote intended context⟩
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in repaired_available

theorem expression_precedence_fixed_parser_tree : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in approvedParser flatTokens = .ok ⟨actual,true⟩ ∧ approvedParser repairedTokens = .ok ⟨intended,false⟩
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ⟨rfl,rfl⟩

theorem expression_precedence_fixed_associativity : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in approvedParser sumTokens = .ok ⟨sumLeft,true⟩
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_constant_not_expression : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ parser environment value request event, evaluate parser environment (.constant value) request ≠ .computed event
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in constant_no_computation

theorem expression_precedence_text_not_expression : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ parser environment tokens request event, evaluate parser environment (.text tokens) request ≠ .computed event
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in text_no_computation

theorem expression_precedence_erased_tree_not_erased_execution : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (present .erase (evaluate approvedParser approved mistaken differing)).reportedTree = none ∧ OperatorPrecedenceLogicError (model approvedParser approved mistaken differing differingEvent rfl) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ⟨rfl,mistaken_is_783 _ _ rfl⟩

theorem expression_precedence_forged_tree_cannot_fix_precedence : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (present (.forge intended) (evaluate approvedParser approved mistaken differing)).reportedTree = some intended ∧ OperatorPrecedenceLogicError (model approvedParser approved mistaken differing differingEvent rfl) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ⟨rfl,mistaken_is_783 _ _ rfl⟩

theorem expression_precedence_audit_preserves_every_history : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ operation request history, (execute operation request history).2 = history ++ [⟨request.occurrence,summary (operation request)⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in execute_audit

theorem expression_precedence_missing_source_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved (.expression none) (differing) = .error .missingSource
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_source_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser approved (.expression none) request)) (differing) [oldAudit]).2 = [oldAudit,⟨(differing : Request).occurrence,.error .missingSource⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_malformed_expression_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved (.expression (some [.atom .a])) (differing) = .error .malformedExpression
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_malformed_expression_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser approved (.expression (some [.atom .a])) request)) (differing) [oldAudit]).2 = [oldAudit,⟨(differing : Request).occurrence,.error .malformedExpression⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_operand_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved (.expression (some [.hole,.plus,.atom .b,.times,.atom .c])) (differing) = .error .missingOperand
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_operand_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser approved (.expression (some [.hole,.plus,.atom .b,.times,.atom .c])) request)) (differing) [oldAudit]).2 = [oldAudit,⟨(differing : Request).occurrence,.error .missingOperand⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_unsupported_operator_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved (.expression (some [.atom .a,.unknown,.atom .b,.times,.atom .c])) (differing) = .error .unsupportedOperator
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_unsupported_operator_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser approved (.expression (some [.atom .a,.unknown,.atom .b,.times,.atom .c])) request)) (differing) [oldAudit]).2 = [oldAudit,⟨(differing : Request).occurrence,.error .unsupportedOperator⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_a_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved (repaired) (⟨31,none,some 1,some 2⟩) = .error .missingA
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_a_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser approved (repaired) request)) (⟨31,none,some 1,some 2⟩) [oldAudit]).2 = [oldAudit,⟨(⟨31,none,some 1,some 2⟩ : Request).occurrence,.error .missingA⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_b_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved (repaired) (⟨31,some 1,none,some 2⟩) = .error .missingB
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_b_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser approved (repaired) request)) (⟨31,some 1,none,some 2⟩) [oldAudit]).2 = [oldAudit,⟨(⟨31,some 1,none,some 2⟩ : Request).occurrence,.error .missingB⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_c_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved (repaired) (⟨31,some 1,some 1,none⟩) = .error .missingC
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_missing_c_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser approved (repaired) request)) (⟨31,some 1,some 1,none⟩) [oldAudit]).2 = [oldAudit,⟨(⟨31,some 1,some 1,none⟩ : Request).occurrence,.error .missingC⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_unapproved_domain_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser zeros (mistaken) (differing) = .error .unapprovedContext
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_unapproved_domain_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser zeros (mistaken) request)) (differing) [oldAudit]).2 = [oldAudit,⟨(differing : Request).occurrence,.error .unapprovedContext⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_denied_explicit : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in evaluate approvedParser approved (.reject) (differing) = .error .denied
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_denied_audited : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in (execute (fun request => present .exact (evaluate approvedParser approved (.reject) request)) (differing) [oldAudit]).2 = [oldAudit,⟨(differing : Request).occurrence,.error .denied⟩]
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_same_raw_expression_grouping : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in tokensOf actual = tokensOf intended
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

theorem expression_precedence_different_operators_not_precedence : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ request event (execution : evaluate approvedParser changedOperators mistaken request = .computed event), ¬ OperatorPrecedenceLogicError (model approvedParser changedOperators mistaken request event execution) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in changed_operators_no_783

theorem expression_precedence_different_operands_not_precedence : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∀ request event (execution : evaluate approvedParser changedOperands mistaken request = .computed event), ¬ OperatorPrecedenceLogicError (model approvedParser changedOperands mistaken request event execution) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in changed_operands_no_783

theorem expression_precedence_non_grouping_logic_differences : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ChangesLogic changedOperators actual changedOperators.intended ∧ ChangesLogic changedOperands actual changedOperands.intended
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in non_grouping_logic_differences

theorem case_783_coincidental_value_on_the_same_expression_path : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in
  OperatorPrecedenceLogicError (model approvedParser approved mistaken coincidental coincidentalEvent rfl) () ∧
    ¬ AlwaysIncorrectControlFlowImplementation (expressionPath approvedParser approved mistaken)
) :=
⟨CWE.ExpressionPrecedenceExamples.current_coincidence_still_783.1, CWE.ExpressionPrecedenceExamples.coincidental_path_not_670⟩

end VulnologyTests.Proofs.ExpressionPrecedenceExamples
