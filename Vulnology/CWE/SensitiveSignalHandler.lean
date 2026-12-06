import Vulnology.CWE.SignalExecution

/-! Prevention obligations belong to an actual sensitive interval, resource
and lifetime. A handler may safely admit reentry before or after that interval.
The entryWhileSensitive relation describes the actual incoming call instant;
coarse before-state labels cannot establish it. No CWE-364 predicate is used. -/
namespace CWE

variable {Machine Event Handler Signal Invocation Context : Type}

structure SignalHandlerExclusion
    (execution : SignalExecution Machine Event Handler Signal Invocation Context)
    (Resource Scope : Type) where
  inScope : Resource → Scope → Prop
  running : Machine → Handler → Invocation → Prop
  sharedState : Handler → Handler → Resource → Scope → Prop
  requiresPrevention : Machine → Handler → Invocation → Handler → Resource → Scope → Prop
  entryWhileSensitive : Machine → Event → Machine → Handler → Invocation → Handler → Invocation → Resource → Scope → Prop

end CWE
