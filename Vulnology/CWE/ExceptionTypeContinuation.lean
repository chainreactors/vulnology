import Vulnology.CWE.ExceptionTypeBreadth
import Vulnology.CWE.CWE705ControlFlowScoping

namespace CWE.ExceptionType

def resumedAt (site : Site T) (cause : T) (destination : Option Location)
    (policy : Site T → T → Option Location → Prop) : ControlResume.Observation (Site T) T Location where
  task := site
  trigger := .detected cause
  destination := destination
  permitted := policy site cause

theorem broadRoute_implies_incorrectContinuation {sub : T → T → Prop} {site : Site T}
    {cause : T} {destination : Option Location} {policy : Site T → T → Option Location → Prop}
    (broad : TooBroad sub site) (route : T → Option Location)
    (observed : destination = route site.nominal)
    (requiresPrecision : ∀ t, policy site cause (route t) → ∃ b ∈ site.bounds, sub t b) :
    IncorrectControlFlowScoping (resumedAt site cause destination policy).model () := by
  apply (ControlResume.Observation.incorrect_iff _).mpr
  exact fun allowed => broad.2 (requiresPrecision site.nominal (observed ▸ allowed))

end CWE.ExceptionType
