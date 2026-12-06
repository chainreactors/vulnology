import Vulnology.CWE.Decision
import Vulnology.CWE.ExceptionalCondition

/-! Required decisions about unusual conditions, including conditions signalled
without a function return. A site must have been reached; `holds` is independent
of the performed decision. The host approves which conditions are unusual and
which checks are required. A missing observation is not an absent check. -/
namespace CWE

structure ExceptionalConditionCheck (Site : Type u) (Condition : Type v)
    extends ExceptionalConditions Site Condition where
  required : Site → Condition → Prop
  check : Site → Condition → Option Bool

end CWE
