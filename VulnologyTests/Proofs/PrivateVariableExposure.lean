import Vulnology.CWE.PrivateVariableExposure

namespace VulnologyTests.Proofs.PrivateVariableExposure

theorem case_767_to_668_provided_critical_field_at_the_denied_access_site : (
open CWE CWE.Encapsulation in ∀ {M V L O S A : Type} (m : MethodAccess M V L) (use : MethodProvision O M S A V L)
  (critical : V → Prop) o s a v site,
  AccessToCriticalPrivateVariableViaPublicMethod m critical (use.invoked o) v →
  m.readsOrModifies (use.invoked o) v site → use.provided o s a v site →
  use.intended o s a v site = some false → ExposureOfResourceToWrongSphere (m.exposure use) o
) :=
open CWE CWE.Encapsulation in fun m use critical o s a v site child accessed provided denied =>
  ⟨s, a, v, site, (MethodAccess.critical_exposure_iff m use critical o s a v site child.1).mpr
    ⟨child, accessed, provided, denied⟩⟩

end VulnologyTests.Proofs.PrivateVariableExposure
