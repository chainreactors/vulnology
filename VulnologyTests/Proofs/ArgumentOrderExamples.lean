import VulnologyExamples.ArgumentOrderExamples

namespace VulnologyTests.Proofs.ArgumentOrderExamples

theorem case_683_swapped_roles_are_an_order_defect : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in FunctionCallWithIncorrectOrderOfArguments swapped ()
) :=
CWE.ArgumentOrderExamples.swapped_roles_are_an_order_defect

theorem case_683_swapped_roles_violate_the_same_complete_contract : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in FunctionCallWithIncorrectlySpecifiedArguments swapped.arguments ()
) :=
CWE.ArgumentOrderExamples.swapped_roles_violate_the_same_complete_contract

theorem case_683_original_order_is_permitted : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in ¬ FunctionCallWithIncorrectOrderOfArguments normal ()
) :=
CWE.ArgumentOrderExamples.original_order_is_permitted

theorem case_683_missing_argument_is_not_automatically_bad_order : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in FunctionCallWithIncorrectNumberOfArguments missing.arguments () ∧
      ¬ FunctionCallWithIncorrectOrderOfArguments missing ()
) :=
CWE.ArgumentOrderExamples.missing_argument_is_not_automatically_bad_order

theorem case_683_wrong_value_is_not_automatically_bad_order : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in FunctionCallWithIncorrectlySpecifiedArgumentValue changedValue.arguments () ∧
      ¬ FunctionCallWithIncorrectOrderOfArguments changedValue ()
) :=
CWE.ArgumentOrderExamples.wrong_value_is_not_automatically_bad_order

theorem case_683_equal_values_do_not_erase_positional_roles : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in FunctionCallWithIncorrectOrderOfArguments equalValueSwap ()
) :=
CWE.ArgumentOrderExamples.equal_values_do_not_erase_positional_roles

theorem case_683_an_approved_alternative_order_is_permitted : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in ¬ FunctionCallWithIncorrectOrderOfArguments eitherOrder ()
) :=
CWE.ArgumentOrderExamples.an_approved_alternative_order_is_permitted

theorem case_683_order_approval_does_not_repair_other_contract_defects : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in FunctionCallWithIncorrectlySpecifiedArguments eitherOrder.arguments () ∧
      ¬ FunctionCallWithIncorrectOrderOfArguments eitherOrder ()
) :=
CWE.ArgumentOrderExamples.order_approval_does_not_repair_other_contract_defects

theorem case_683_checked_calls_exclude_bad_order : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in ∀ (registry callee expressions request invocation)
    (actual : evaluate registry (.checkedInvoke callee expressions) request = .called invocation), ¬ FunctionCallWithIncorrectOrderOfArguments
      (ArgumentOrderProtocol.model registry (.checkedInvoke callee expressions) request invocation actual) ()
) :=
CWE.ArgumentOrderExamples.checked_calls_exclude_bad_order

theorem case_683_unavailable_signature_is_an_error : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in evaluate approvedRegistry (.invoke .unknown normalExpressions) ordinary = .error .missingSignature
) :=
CWE.ArgumentOrderExamples.unavailable_signature_is_an_error

theorem case_683_unavailable_argument_is_an_error : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in evaluate approvedRegistry (.invoke .orderOnly [.variable none]) ordinary = .error .missingReference
) :=
CWE.ArgumentOrderExamples.unavailable_argument_is_an_error

theorem case_683_rejected_order_retains_history : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ∀ history : List Audit, (execute (fun request => present .exact (evaluate approvedRegistry (.checkedInvoke .orderOnly [.variable (some .destination), .variable (some .source)]) request)) ⟨41, some ordinary⟩ history).2 = history ++ [⟨41, .error .contractRejected⟩]
) :=
CWE.ArgumentOrderExamples.rejected_order_retains_history

theorem case_683_unknown_signature_retains_history : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.ArgumentOrderExamples in ∀ (history : List Audit), let operation := fun request => present .exact (evaluate approvedRegistry (.invoke .unknown normalExpressions) request)
    (execute operation ⟨41, some ordinary⟩ history).2 =
      history ++ [⟨41, .error .missingSignature⟩]
) :=
CWE.ArgumentOrderExamples.unknown_signature_retains_history

end VulnologyTests.Proofs.ArgumentOrderExamples
