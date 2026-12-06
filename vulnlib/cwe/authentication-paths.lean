/-! Alternate paths/channels under one fixed actor, session, target, version
and context. `admitted ... none` is a feasible admission with known absence of
authentication, not a missing log. Paths can be endpoints, channels or complete
call paths; routes must bind the same actual functionality on both paths. -/
namespace CWE

structure AuthenticationPaths (Context : Type u) (Path : Type v) (Function : Type w) where
  inScope : Context → Prop
  primary : Context → Path
  available : Context → Path → Prop
  routes : Context → Path → Function → Prop
  required : Context → Function → Prop
  admitted : Context → Path → Option Bool → Prop

end CWE
