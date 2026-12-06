import Vulnology.CWE.ResourceLifetime

/-! Application initialization is distinct from physical storage contents or
language defaults. Unknown knowledge supplies neither initialized nor known
uninitialized evidence. Obligations and complete contract violations are
independently approved; enumerating today's leaves cannot define the Class. -/
namespace CWE

inductive InitializationState where
  | uninitialized | initialized
  deriving DecidableEq

structure ResourceInitialization (Resource : Type u) (Moment : Type v) where
  history : ResourceHistory Resource Moment
  due : Resource → Moment → Prop
  critical : Resource → Prop
  isVariable : Resource → Prop
  state : Resource → Moment → Option InitializationState
  violatesContract : Resource → Moment → Prop

end CWE
