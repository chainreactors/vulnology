import Vulnology.CWE.ArgumentOrder
import Vulnology.CWE.FunctionArgumentsProtocol

namespace CWE.ArgumentOrderProtocol

open FunctionArgumentsProtocol

/-- A known absent formal slot has no ordering requirement. This does not
recover missing source information: the interpreter requires the complete
approved signature before it can produce an actual invocation. -/
def orderAllowed (signature : Signature) (arguments : List Argument) : Bool :=
  formalSlotsAllow signature arguments (fun slot operand => roleAllowed slot operand.role)

/-- Interpret positional roles using the existing complete signature and
actual operand evaluation. Count, type, value and reference remain separate. -/
def model (registry : Registry) (program : Program) (request : Request) (invocation : Invocation request)
    (actual : evaluate registry program request = .called invocation) :
    FunctionArgumentOrder Unit Callee Argument Unit Receipt Tag Value Variable where
  arguments := FunctionArgumentsProtocol.model registry program request invocation actual
  allowed _ callee arguments := ∀ signature, registry callee = some signature →
    orderAllowed signature arguments = true

theorem refines (registry program request invocation actual) :
    (model registry program request invocation actual).Refines := by
  intro call callee arguments correct
  rcases correct_components correct with ⟨signature, approved, _, each⟩
  intro other same
  rw [approved] at same
  cases same
  apply List.all_eq_true.mpr
  intro entry member
  rcases each entry member with ⟨slot, present, _, _, _, ordered⟩
  simpa only [present] using ordered

theorem incorrect_order_iff {registry program request invocation actual} :
    FunctionCallWithIncorrectOrderOfArguments (model registry program request invocation actual) () ↔
      ¬ (model registry program request invocation actual).allowed () invocation.callee invocation.arguments :=
  FunctionArgumentsProtocol.defect_iff (program := program) (actual := actual) _

theorem approved_order_iff {registry program request invocation actual signature}
    (approved : registry invocation.callee = some signature) :
    FunctionCallWithIncorrectOrderOfArguments (model registry program request invocation actual) () ↔
      orderAllowed signature invocation.arguments ≠ true := by
  rw [incorrect_order_iff]
  simp only [model, approved, Option.some.injEq, forall_eq']

theorem checked_no_683 {registry callee expressions request invocation}
    (actual : evaluate registry (.checkedInvoke callee expressions) request = .called invocation) :
    ¬ FunctionCallWithIncorrectOrderOfArguments
      (model registry (.checkedInvoke callee expressions) request invocation actual) () := by
  intro wrong
  exact checked_no_628 actual (wrongOrder_implies_incorrectArguments (refines _ _ _ _ _) wrong)

end CWE.ArgumentOrderProtocol
