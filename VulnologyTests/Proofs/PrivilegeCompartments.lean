import Vulnology.CWE.PrivilegeCompartments

namespace VulnologyTests.Proofs.PrivilegeCompartments

theorem case_653_identical_rights : (
open CWE in ∀ {O S D R K : Type} (m : PrivilegeCompartments O S D R K) {o}, (∀ a b, m.paired o a b → ∀ r k, m.authority.intended o (m.owner o a) a r k = m.authority.intended o (m.owner o b) b r k) → ¬ ImproperIsolationOrCompartmentalization m o
) :=
by apply CWE.PrivilegeCompartments.equal_rights

theorem case_653_effective_separation : (
open CWE in ∀ {O S D R K : Type} (m : PrivilegeCompartments O S D R K) {o}, (∀ a b r k, m.contrast o a b r k → m.requiresDistinct o a b → m.owner o a ≠ m.owner o b) → (∀ a b r k, m.contrast o a b r k → ¬ m.authority.provided o (m.owner o a) a r k) → ¬ ImproperIsolationOrCompartmentalization m o
) :=
by apply CWE.PrivilegeCompartments.confined

theorem case_653_provided_right : (
open CWE in ∀ {O S D R K : Type} {m : PrivilegeCompartments O S D R K} {o a b r k}, m.contrast o a b r k → m.authority.provided o (m.owner o a) a r k → ImproperIsolationOrCompartmentalization m o ∧ ExposureOfResourceToWrongSphere m.authority o
) :=
by apply CWE.PrivilegeCompartments.exposed_right

theorem case_653_shared_without_observed_access : (
open CWE in ImproperIsolationOrCompartmentalization PrivilegeCompartments.sharedPlacement () ∧ ¬ ExposureOfResourceToWrongSphere PrivilegeCompartments.sharedPlacement.authority ()
) :=
by apply CWE.PrivilegeCompartments.shared_boundary_without_use

end VulnologyTests.Proofs.PrivilegeCompartments
