import Vulnology.CWE.FunctionArguments

namespace CWE

/-- An independently approved ordering rule for the actual ordered operands.
The rule may allow several orders. It does not redefine the complete argument
contract, nor require that reordering repairs every other argument defect. -/
structure FunctionArgumentOrder (Call : Type u) (Function : Type v) (Argument : Type w)
    (Environment : Type x) (Outcome : Type y) (Tag : Type z) (Value : Type a) (Reference : Type b) where
  arguments : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference
  allowed : Call → Function → List Argument → Prop

def FunctionCallWithIncorrectOrderOfArguments
    (m : FunctionArgumentOrder Call Function Argument Environment Outcome Tag Value Reference)
    (call : Call) : Prop :=
  m.arguments.ObservedDefect call (fun function arguments => ¬ m.allowed call function arguments)

/-- The complete contract must actually include the same ordering rule before
a child witness establishes CWE-628. Catalogue ancestry alone is insufficient. -/
def FunctionArgumentOrder.Refines
    (m : FunctionArgumentOrder Call Function Argument Environment Outcome Tag Value Reference) : Prop :=
  ∀ call function arguments, m.arguments.correct call function arguments → m.allowed call function arguments

theorem wrongOrder_implies_incorrectArguments
    {m : FunctionArgumentOrder Call Function Argument Environment Outcome Tag Value Reference}
    (approval : m.Refines) {call} (wrong : FunctionCallWithIncorrectOrderOfArguments m call) :
    FunctionCallWithIncorrectlySpecifiedArguments m.arguments call := by
  rcases wrong with ⟨scope, function, arguments, environment, outcome, invoked, defect⟩
  exact ⟨scope, function, arguments, environment, outcome, invoked,
    fun correct => defect (approval call function arguments correct)⟩

theorem correct_order_excludes_order_defect
    {m : FunctionArgumentOrder Call Function Argument Environment Outcome Tag Value Reference} {call}
    (ordered : ∀ function arguments environment outcome,
      m.arguments.Invoked call function arguments environment outcome → m.allowed call function arguments) :
    ¬ FunctionCallWithIncorrectOrderOfArguments m call := by
  rintro ⟨_, function, arguments, environment, outcome, invoked, wrong⟩
  exact wrong (ordered function arguments environment outcome invoked)

end CWE
