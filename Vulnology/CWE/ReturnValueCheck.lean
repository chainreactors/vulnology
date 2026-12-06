import Vulnology.CWE.Decision

/-! A completed invocation has one actual return value. `none` in `returned`
means there is no returned value in this interpretation; `none` in `check`
means the value was not checked. True signals an error/exceptional condition.
Call includes the invocation identity, receiver and execution context. Required
checks and the reference condition are independent host-approved contracts. -/
namespace CWE

structure ReturnValueCheck (Call : Type u) (Value : Type v) where
  inScope : Call → Prop
  returned : Call → Option Value
  requiresCheck : Call → Value → Prop
  exceptional : Call → Value → Prop
  check : Call → Value → Option Bool

structure UnexpectedReturn (Call : Type u) (Value : Type v) where
  returns : ReturnValueCheck Call Value
  legitimate : Call → Value → Prop
  expected : Call → Value → Prop

end CWE
