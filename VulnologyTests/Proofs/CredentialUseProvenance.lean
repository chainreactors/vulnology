import Vulnology.CWE.CredentialUseProvenance

namespace VulnologyTests.Proofs.CredentialUseProvenance

theorem case_798_to_1391_observed_selected_credential : (
open CWE in
∀ {S D C P : Type} {m : HardCodedCredential S D C} {a : CredentialAcquisition S D C P} {site plan}
    (same : a.use = m.use) (child : UseOfHardCodedCredentials m site)
    (feasible : a.feasible site plan) (result : a.produces site plan = m.use.credential site)
    (outside : ∀ c, m.use.credential site = some c → ¬ a.attackerAuthorized site c),
  UseOfWeakCredentials a site
) :=
@CWE.embeddedCredential_with_observation_is_weak

theorem case_1392_to_1391_observed_selected_credential : (
open CWE in
∀ {S D C P : Type} {m : DefaultCredential S D C} {a : CredentialAcquisition S D C P} {site plan}
    (same : a.use = m.use) (child : UseOfDefaultCredentials m site)
    (feasible : a.feasible site plan) (result : a.produces site plan = m.use.credential site)
    (outside : ∀ c, m.use.credential site = some c → ¬ a.attackerAuthorized site c),
  UseOfWeakCredentials a site
) :=
@CWE.factoryCredential_with_observation_is_weak

end VulnologyTests.Proofs.CredentialUseProvenance
