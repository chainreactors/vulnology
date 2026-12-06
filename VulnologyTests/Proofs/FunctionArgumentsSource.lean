import Vulnology.CWE.FunctionArgumentsSource

namespace VulnologyTests.Proofs.FunctionArgumentsSource

theorem source_arguments_order_refines_complete_contract : (
∀ (evidence : CWE.FunctionArgumentsSource.Evidence), CWE.FunctionCallWithIncorrectOrderOfArguments evidence.orderModel () → CWE.FunctionCallWithIncorrectlySpecifiedArguments evidence.argumentsModel ()
) :=
CWE.FunctionArgumentsSource.Evidence.order_implies_arguments

theorem source_arguments_exact_callee_and_operands : (
∀ (evidence : CWE.FunctionArgumentsSource.Evidence), evidence.invocation.callee = evidence.prepared.approval.target ∧ CWE.FunctionArgumentsProtocol.evaluateArguments evidence.prepared.request evidence.prepared.expressions = .ok evidence.invocation.arguments
) :=
CWE.FunctionArgumentsSource.Evidence.actual_callee_and_operands

theorem source_arguments_same_approved_signature : (
∀ (evidence : CWE.FunctionArgumentsSource.Evidence), evidence.prepared.registry evidence.invocation.callee = some evidence.prepared.approval.signature
) :=
CWE.FunctionArgumentsSource.Evidence.same_approved_signature

theorem source_arguments_every_result_retains_history : (
∀ rule report input approval environment history, (CWE.FunctionArgumentsSource.execute rule report input approval environment history).2 = history ++ [⟨input.occurrence, CWE.FunctionArgumentsSource.assess rule report input approval environment⟩]
) :=
CWE.FunctionArgumentsSource.every_assessment_retains_history

theorem source_arguments_every_error_retains_reason : (
∀ rule report input approval environment reason, CWE.FunctionArgumentsSource.assess rule report input approval environment = .error reason ↔ CWE.FunctionArgumentsSource.inspect report input approval environment = .error reason
) :=
CWE.FunctionArgumentsSource.assessment_preserves_exact_error

theorem source_arguments_no_language_fallback : (
CWE.FunctionArgumentsSource.integerLimit "other" (some 64) = .error .unsupportedLanguage
) :=
by rfl

theorem source_arguments_span_utf8_exact : (
(SourceByteSpan.mk 1 4).read "a中b" = some "中"
) :=
by rfl

theorem source_arguments_span_utf8_split_start : (
(SourceByteSpan.mk 2 4).read "a中b" = none
) :=
by rfl

theorem source_arguments_span_utf8_split_end : (
(SourceByteSpan.mk 1 3).read "a中b" = none
) :=
by rfl

theorem source_arguments_span_reversed : (
(SourceByteSpan.mk 4 1).read "a中b" = none
) :=
by rfl

theorem source_arguments_span_past_end : (
(SourceByteSpan.mk 0 7).read "a中b" = none
) :=
by rfl

theorem source_arguments_span_empty : (
(SourceByteSpan.mk 4 4).read "a中b" = some ""
) :=
by rfl

theorem source_arguments_identifier_exact : (
SourceByteSpan.identifier "(name)" 1 "name" = true
) :=
by rfl

theorem source_arguments_identifier_suffix : (
SourceByteSpan.identifier "xname" 1 "name" = false
) :=
by rfl

theorem source_arguments_identifier_prefix : (
SourceByteSpan.identifier "namex" 0 "name" = false
) :=
by rfl

theorem source_arguments_identifier_unicode_before : (
SourceByteSpan.identifier "中name" 3 "name" = false
) :=
by rfl

theorem source_arguments_identifier_unicode_after : (
SourceByteSpan.identifier "name中" 0 "name" = false
) :=
by rfl

theorem source_arguments_identifier_escaped_after : (
SourceByteSpan.identifier "name\\u1234" 0 "name" = false
) :=
by rfl

theorem source_arguments_shadowed_boolean_is_parameter : (
(DirectCallSource.Argument.mk "boolean" ⟨0, 4⟩ none).read "go" "true" [⟨"true", 8, "bool"⟩] = .error (.wrongArgumentSpelling 0)
) :=
by rfl

theorem source_arguments_literal_zero_has_numeric_type : (
(DirectCallSource.Argument.mk "number" ⟨0, 1⟩ none).read "go" "0" [] = .ok (.number 0, .integer)
) :=
by rfl

theorem source_arguments_leading_zero_is_not_decimal : (
(DirectCallSource.Argument.mk "number" ⟨0, 2⟩ none).read "go" "07" [] = .error (.invalidNumber 0)
) :=
by rfl

theorem source_arguments_literal_unsafe_integer : (
(DirectCallSource.Argument.mk "number" ⟨0, 16⟩ none).read "typescript" "9007199254740992" [] = .error (.inexactNumber 0)
) :=
by rfl

theorem source_arguments_every_rule_refines_complete_contract : (
∀ (rule : CWE.FunctionArgumentsSource.Rule) (evidence : CWE.FunctionArgumentsSource.Evidence), rule.meaning evidence → CWE.FunctionCallWithIncorrectlySpecifiedArguments evidence.argumentsModel ()
) :=
CWE.FunctionArgumentsSource.Rule.meaning_implies_arguments

end VulnologyTests.Proofs.FunctionArgumentsSource
