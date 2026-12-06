import Vulnology.CWE.Decision

/-! A privilege-drop attempt and its actual resulting authority. Capabilities
need not form a scalar level: supplementary groups, credentials and delegated
rights belong in the same approved postcondition. The check may inspect state
directly; no function-return checking mechanism is imposed. -/
namespace CWE

structure PrivilegeDropCheck (Attempt : Type u) (Capability : Type v) where
  inScope : Attempt → Prop
  attempted : Attempt → Prop
  expected : Attempt → Capability → Prop
  actual : Attempt → Capability → Prop
  check : Attempt → Option Bool

abbrev PrivilegeDropCheck.Succeeded (m : PrivilegeDropCheck Attempt Capability) (attempt : Attempt) : Prop :=
  ∀ capability, m.actual attempt capability ↔ m.expected attempt capability

end CWE
