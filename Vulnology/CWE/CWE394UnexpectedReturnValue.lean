import Vulnology.CWE.Decision
import Vulnology.CWE.CWE253IncorrectReturnValueCheck

/-! CWE-394, Base. A legitimate but caller-unexpected returned value is not
recognized as requiring attention. Invalid producer values are distinct. The
approved `expected` contract includes intentionally ignored statuses; an unknown
value safely routed to an exceptional branch is recognized, not unchecked. -/
namespace CWE

abbrev UnexpectedReturnValue (m : UnexpectedReturn Call Value) (call : Call) : Prop :=
  m.returns.inScope call ∧ ∃ value, m.returns.returned call = some value ∧
    m.returns.requiresCheck call value ∧ m.legitimate call value ∧
      ¬ m.expected call value ∧ m.returns.check call value ≠ some true

end CWE
