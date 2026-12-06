import Vulnology.CWE.ResourceInitialization

/-! Actual use concerns the same resource instance and the initialization
knowledge at that use. Unpredictable/unintended results are an independent
target property, not an inferred exploit or a mandatory crash. -/
namespace CWE

structure InitializationUse (Resource : Type u) (Moment : Type v) (Use : Type w) where
  initialization : ResourceInitialization Resource Moment
  uses : Use → Resource → Moment → Prop
  unreliable : Use → Prop

/-- Keep the actual use and initialization knowledge on the same instance and moment. -/
abbrev InitializationUse.usedUninitialized (m : InitializationUse Resource Moment Use)
    (use : Use) (resource : Resource) (moment : Moment) : Prop :=
  m.uses use resource moment ∧ m.initialization.state resource moment = some .uninitialized

end CWE
