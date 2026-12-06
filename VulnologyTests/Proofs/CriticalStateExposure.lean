import Vulnology.CWE.CriticalStateExposure

namespace VulnologyTests.Proofs.CriticalStateExposure

theorem case_642_to_668 : (
open CWE StoredState in ∀ {O D L A B G : Type} {m : StoredState O D L A B} {p : ControlSphereExposure O G A D B} {o : O} (_ : ExternalControlOfCriticalStateData m o) (sphere : L → G) (_ : ∀ d l a b, m.stored o d l → m.critical o d → m.accessible o l a b → p.provided o (sphere l) a d b) (_ : ∀ d l a b, m.stored o d l → m.permitted o l a b = some false → p.intended o (sphere l) a d b = some false), ExposureOfResourceToWrongSphere p o
) :=
by intro O D L A B G m p o bad sphere provision intent; exact CWE.StoredState.to_exposure (m := m) (p := p) (o := o) (bad := bad) (sphere := sphere) (provision := provision) (intent := intent)

end VulnologyTests.Proofs.CriticalStateExposure
