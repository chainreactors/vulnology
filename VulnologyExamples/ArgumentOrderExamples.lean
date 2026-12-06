import Vulnology.CWE.ArgumentOrderProtocol
import VulnologyExamples.FunctionArgumentsExamples

namespace CWE.ArgumentOrderExamples

open FunctionArgumentsProtocol FunctionArgumentsExamples

abbrev swapped := ArgumentOrderProtocol.model approvedRegistry reversed ordinary orderEvent rfl
abbrev normal := ArgumentOrderProtocol.model approvedRegistry unchecked ordinary normalEvent rfl
abbrev missing := ArgumentOrderProtocol.model approvedRegistry tooFew ordinary countEvent rfl
abbrev changedValue := ArgumentOrderProtocol.model approvedRegistry unchecked changedRequest valueEvent rfl

theorem swapped_roles_are_an_order_defect : FunctionCallWithIncorrectOrderOfArguments swapped () := by
  rw [ArgumentOrderProtocol.approved_order_iff rfl]
  decide

theorem swapped_roles_violate_the_same_complete_contract :
    FunctionCallWithIncorrectlySpecifiedArguments swapped.arguments () :=
  wrongOrder_implies_incorrectArguments (ArgumentOrderProtocol.refines _ _ _ _ _)
    swapped_roles_are_an_order_defect

theorem original_order_is_permitted : ¬ FunctionCallWithIncorrectOrderOfArguments normal () := by
  rw [ArgumentOrderProtocol.approved_order_iff rfl]
  decide

theorem missing_argument_is_not_automatically_bad_order :
    FunctionCallWithIncorrectNumberOfArguments missing.arguments () ∧
      ¬ FunctionCallWithIncorrectOrderOfArguments missing () := by
  refine ⟨count_wrong, ?_⟩
  rw [ArgumentOrderProtocol.approved_order_iff rfl]
  decide

theorem wrong_value_is_not_automatically_bad_order :
    FunctionCallWithIncorrectlySpecifiedArgumentValue changedValue.arguments () ∧
      ¬ FunctionCallWithIncorrectOrderOfArguments changedValue () := by
  refine ⟨value_wrong, ?_⟩
  rw [ArgumentOrderProtocol.approved_order_iff rfl]
  decide

def equalValues : Request := { ordinary with destination := some (.number 3) }
def equalValueEvent : Invocation equalValues :=
  ⟨.orderOnly, [{ destination with value := .number 3 }, source]⟩
abbrev equalValueSwap := ArgumentOrderProtocol.model approvedRegistry reversed equalValues equalValueEvent rfl

theorem equal_values_do_not_erase_positional_roles :
    FunctionCallWithIncorrectOrderOfArguments equalValueSwap () := by
  rw [ArgumentOrderProtocol.approved_order_iff rfl]
  decide

def eitherOrder := { swapped with
  allowed := fun _ _ arguments => arguments = [source, destination] ∨ arguments = [destination, source] }

theorem an_approved_alternative_order_is_permitted :
    ¬ FunctionCallWithIncorrectOrderOfArguments eitherOrder () := by
  rintro ⟨_, callee, arguments, environment, outcome, ⟨⟨rfl, rfl, rfl, rfl⟩, _, _⟩, wrong⟩
  exact wrong (Or.inr rfl)

theorem order_approval_does_not_repair_other_contract_defects :
    FunctionCallWithIncorrectlySpecifiedArguments eitherOrder.arguments () ∧
      ¬ FunctionCallWithIncorrectOrderOfArguments eitherOrder () :=
  ⟨order_wrong, an_approved_alternative_order_is_permitted⟩

theorem checked_calls_exclude_bad_order (registry callee expressions request invocation)
    (actual : evaluate registry (.checkedInvoke callee expressions) request = .called invocation) :
    ¬ FunctionCallWithIncorrectOrderOfArguments
      (ArgumentOrderProtocol.model registry (.checkedInvoke callee expressions) request invocation actual) () :=
  ArgumentOrderProtocol.checked_no_683 actual

theorem unavailable_signature_is_an_error :
    evaluate approvedRegistry (.invoke .unknown normalExpressions) ordinary = .error .missingSignature := rfl

theorem unavailable_argument_is_an_error :
    evaluate approvedRegistry (.invoke .orderOnly [.variable none]) ordinary = .error .missingReference := rfl

theorem rejected_order_retains_history (history : List Audit) :
    let operation := fun request => present .exact
      (evaluate approvedRegistry (.checkedInvoke .orderOnly [.variable (some .destination), .variable (some .source)]) request)
    (execute operation ⟨41, some ordinary⟩ history).2 =
      history ++ [⟨41, .error .contractRejected⟩] := rfl

theorem unknown_signature_retains_history (history : List Audit) :
    let operation := fun request => present .exact (evaluate approvedRegistry (.invoke .unknown normalExpressions) request)
    (execute operation ⟨41, some ordinary⟩ history).2 =
      history ++ [⟨41, .error .missingSignature⟩] := rfl

end CWE.ArgumentOrderExamples
