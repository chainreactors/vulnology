import Vulnology.Theories.SpecifiedBehavior

namespace CWE.ControlFlow

/-- A path lists the control locations reached at the observation boundary.
The performance relation permits multiple feasible paths for one trigger.
An empty path can be an observed stop; an absent performance is unknown. -/
abbrev Model (Context Site Trigger Location : Type) :=
  SpecifiedBehavior.Model Context Site Trigger (List Location)

end CWE.ControlFlow

namespace CWE

def InsufficientControlFlowManagement (m : ControlFlow.Model C S T L) (c : C) : Prop :=
  SpecifiedBehavior.Violation m c

end CWE
