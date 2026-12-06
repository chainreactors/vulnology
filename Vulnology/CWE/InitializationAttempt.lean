import Vulnology.CWE.ResourceInitialization

/-! Initializer attempts have their own independently approved full contract.
A handled refusal/error is not inferred to be incorrect initialization merely
because no value was produced, and current state cannot invent an old attempt. -/
namespace CWE

structure InitializationAttempt (Resource : Type u) (Moment : Type v) (Attempt : Type w) where
  initialization : ResourceInitialization Resource Moment
  attempts : Attempt → Resource → Moment → Prop
  violatesContract : Attempt → Prop

end CWE
