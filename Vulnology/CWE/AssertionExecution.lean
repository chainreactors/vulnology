import Vulnology.Theories.TransitionSystem

/-! Assertion reachability is actual attacker-feasible control flow. A failed
assertion must itself cause application exit or another effect exceeding an
independently approved necessity contract. Ordinary errors and deliberate exits
are not assertion failures. Application exit is an explicit alternative. -/
namespace CWE

structure AssertionExecution (Context Input State Event Site : Type) where
  inScope : Context → Prop
  attackerCanSupply : Context → Input → Prop
  initial : Context → Input → State
  step : Context → Input → State → Event → State → Prop
  assertionFailed : Context → Input → State → Event → State → Site → Prop
  applicationExit : State → State → Prop
  moreSevereThanNecessary : Context → Input → Site → State → State → Prop

end CWE
