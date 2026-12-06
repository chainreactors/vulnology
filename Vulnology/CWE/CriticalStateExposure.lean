import Vulnology.CWE.CriticalStateLocation
import Vulnology.CWE.ControlSphereModel

namespace CWE.StoredState

theorem to_exposure {m : StoredState O D L A B} {p : ControlSphereExposure O G A D B} {o : O}
    (bad : ExternalControlOfCriticalStateData m o)
    (sphere : L → G)
    (provision : ∀ d l a b, m.stored o d l → m.critical o d → m.accessible o l a b →
      p.provided o (sphere l) a d b)
    (intent : ∀ d l a b, m.stored o d l → m.permitted o l a b = some false →
      p.intended o (sphere l) a d b = some false) :
    ExposureOfResourceToWrongSphere p o := by
  obtain ⟨d,l,a,b,stored,critical,access,denied⟩ := bad
  exact actual_unintended_provision_is_668 (provision d l a b stored critical access) (intent d l a b stored denied)

theorem read_without_provision {m : StoredState O D L A B} {p : ControlSphereExposure O G A D B} {o : O}
    (bad : ExternalControlOfCriticalStateData m o) (absent : ∀ g a d b, ¬ p.provided o g a d b) :
    ExternalControlOfCriticalStateData m o ∧ ¬ ExposureOfResourceToWrongSphere p o :=
  ⟨bad, no_actual_provision_excludes_668 absent⟩

end CWE.StoredState
