import Vulnology.CWE.MutableHandoff
import Vulnology.CWE.ControlSphereModel

namespace CWE.MutableHandoff

/-- Authority to modify a particular object at the observed handoff. Both
sphere membership and intended write access are supplied independently. -/
structure WritePolicy (Event Sphere Actor Object : Type) where
  member : Event → Sphere → Actor → Prop
  intended : Event → Sphere → Actor → Object → Option Bool

def WritePolicy.exposure (policy : WritePolicy Event Sphere Actor Object)
    (observe : Event → Delivery Actor Object) : ControlSphereExposure Event Sphere Actor Object Unit where
  provided e s a o _ := (observe e).recipient = some a ∧ policy.member e s a ∧ o ∈ (observe e).writable
  intended e s a o _ := policy.intended e s a o

/-- A policy may allow mutation of some objects delivered with this one. -/
theorem denied_shared_object_exposes {policy : WritePolicy Event Sphere Actor Object}
    {observe : Event → Delivery Actor Object} {e q u object}
    (violation : Violates q (observe e) u) (shared : (observe e).Shared object)
    (denied : ∀ a, (observe e).recipient = some a → u a →
      ∃ s, policy.member e s a ∧ policy.intended e s a object = some false) :
    ExposureOfResourceToWrongSphere (policy.exposure observe) e := by
  obtain ⟨_, a, delivered, untrusted, _⟩ := violation
  obtain ⟨s, member, intent⟩ := denied a delivered untrusted
  exact actual_unintended_provision_is_668 (behavior := ()) ⟨delivered, member, shared.2⟩ intent

theorem denied_handoff_exposes {policy : WritePolicy Event Sphere Actor Object}
    {observe : Event → Delivery Actor Object} {e q u}
    (violation : Violates q (observe e) u)
    (denied : ∀ a, (observe e).recipient = some a → u a →
      ∀ o, (observe e).Shared o → ∃ s, policy.member e s a ∧ policy.intended e s a o = some false) :
    ExposureOfResourceToWrongSphere (policy.exposure observe) e := by
  obtain ⟨_, _, _, o, shared⟩ := violation.2
  exact denied_shared_object_exposes violation shared fun actor received trust =>
    denied actor received trust o shared

end CWE.MutableHandoff
