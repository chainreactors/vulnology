import Vulnology.CWE.EditionBoundaries

namespace VulnologyTests.Proofs.EditionBoundaries

theorem case_426_without_stored_state : (
open CWE SearchOrder SearchOrder.Examples EditionBoundary in UntrustedSearchPath (pair rotating) author glossary () ∧ ¬ ExternalControlOfCriticalStateData transient ()
) :=
CWE.EditionBoundary.transient_request

theorem case_426_without_sphere_change : (
open CWE SearchOrder SearchOrder.Examples EditionBoundary in UntrustedSearchPath (pair rotating) author glossary () ∧ ¬ ExternalInfluenceOfSphereDefinition (membership (fun _ => some true)) ()
) :=
CWE.EditionBoundary.stable_membership

theorem case_642_without_provision : (
open CWE SearchOrder SearchOrder.Examples EditionBoundary in ExternalControlOfCriticalStateData publicState () ∧ ¬ ExposureOfResourceToWrongSphere unpublished ()
) :=
CWE.EditionBoundary.accessible_storage

theorem case_673_with_controlled_lifetime : (
open CWE SearchOrder SearchOrder.Examples EditionBoundary in ExternalInfluenceOfSphereDefinition (membership some) () ∧ ¬ ImproperResourceControl maintained ()
) :=
CWE.EditionBoundary.controlled_lifetime

end VulnologyTests.Proofs.EditionBoundaries
