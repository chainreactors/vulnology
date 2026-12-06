import Vulnology.CWE.ControlSphereModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.ControlSphereModel__CWE664ResourceControl

theorem case_668_to_664_lifecycle_control : (
open CWE in ∀ {S Sphere A R B Event : Type} (m : ControlSphereExposure S Sphere A R B) (p : ResourceProtocol S Event R)
    (initial state : S),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → ExposureOfResourceToWrongSphere m state →
    (∀ sphere actor resource behavior, m.provided state sphere actor resource behavior → p.inScope state resource) →
    (∀ sphere actor resource behavior, m.provided state sphere actor resource behavior → p.controlled state resource →
      m.intended state sphere actor resource behavior = some true) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state reached wrong => by
  intro scope contract
  obtain ⟨sphere,actor,resource,behavior,given,denied⟩ := wrong
  apply p.loss_at reached (scope sphere actor resource behavior given)
  intro controlled
  have conflict := denied.symm.trans (contract sphere actor resource behavior given controlled)
  contradiction

end VulnologyTests.Proofs.ControlSphereModel__CWE664ResourceControl
