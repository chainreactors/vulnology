import Vulnology.CWE.CredentialProvenanceModel
import Vulnology.CWE.CredentialAcquisitionModel

namespace CWE

theorem selectedCredential_with_observation_is_weak
    {a : CredentialAcquisition S D C P} {site plan}
    (selected : ∃ credential, a.use.Used site credential)
    (feasible : a.feasible site plan)
    (result : a.produces site plan = a.use.credential site)
    (outside : ∀ c, a.use.credential site = some c → ¬ a.attackerAuthorized site c) :
    UseOfWeakCredentials a site := by
  obtain ⟨c, used⟩ := selected
  exact ⟨c, used, outside c used.2.2.1, plan, feasible, result.trans used.2.2.1⟩

theorem embeddedCredential_with_observation_is_weak
    {m : HardCodedCredential S D C} {a : CredentialAcquisition S D C P} {site plan}
    (same : a.use = m.use) (child : UseOfHardCodedCredentials m site)
    (feasible : a.feasible site plan) (result : a.produces site plan = m.use.credential site)
    (outside : ∀ c, m.use.credential site = some c → ¬ a.attackerAuthorized site c) :
    UseOfWeakCredentials a site := by
  obtain ⟨c, used, _⟩ := child
  apply selectedCredential_with_observation_is_weak (plan := plan)
  · exact ⟨c, same.symm ▸ used⟩
  · exact feasible
  · simpa only [same] using result
  · simpa only [same] using outside

theorem factoryCredential_with_observation_is_weak
    {m : DefaultCredential S D C} {a : CredentialAcquisition S D C P} {site plan}
    (same : a.use = m.use) (child : UseOfDefaultCredentials m site)
    (feasible : a.feasible site plan) (result : a.produces site plan = m.use.credential site)
    (outside : ∀ c, m.use.credential site = some c → ¬ a.attackerAuthorized site c) :
    UseOfWeakCredentials a site := by
  obtain ⟨_, c, used, _⟩ := child
  apply selectedCredential_with_observation_is_weak (plan := plan)
  · exact ⟨c, same.symm ▸ used⟩
  · exact feasible
  · simpa only [same] using result
  · simpa only [same] using outside

def recordedCredential (use : CredentialUse S D C) (observed : S → Option C)
    (authorized : S → C → Prop) : CredentialAcquisition S D C Unit where
  use := use
  method := fun _ => .reuse
  feasible := fun site _ => (observed site).isSome = true
  produces := fun site _ => observed site
  attackerAuthorized := authorized

end CWE
