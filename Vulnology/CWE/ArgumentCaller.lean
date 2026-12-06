import Vulnology.CWE.FunctionArguments
import Vulnology.Mod.CallerSpecification

namespace CWE.FunctionArguments

variable {m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference}
  {required : Call → Function → Environment → CallerSpecification.Origin → Prop}

def callerContract (m : FunctionArguments Call Function Argument Environment Outcome Tag Value Reference)
    (required : Call → Function → Environment → CallerSpecification.Origin → Prop) :
    CallerSpecification.Model Call Function Environment (List Argument × Outcome) Unit where
  behavior _ := {
    inScope := m.use.inScope
    specified _ _ _ := True
    performs call function environment result := m.Invoked call function result.1 environment result.2
    conforms call function _ result := m.correct call function result.1 }
  required call function environment authority _ := required call function environment authority

theorem improperArguments_imply_callerViolation {call}
    (bad : FunctionCallWithIncorrectlySpecifiedArguments m call)
    (applies : ∀ function arguments environment outcome,
      m.Invoked call function arguments environment outcome → ¬ m.correct call function arguments →
      ∃ authority, required call function environment authority) :
    ImproperFollowingOfSpecificationByCaller (m.callerContract required) call := by
  obtain ⟨scope, function, arguments, environment, outcome, invoked, wrong⟩ := bad
  obtain ⟨authority, obligation⟩ := applies function arguments environment outcome invoked wrong
  exact ⟨authority, (), scope, function, environment, (arguments, outcome),
    ⟨trivial, obligation⟩, invoked, wrong⟩

end CWE.FunctionArguments
