import Vulnology.CWE.AuthenticationModel

/-! Password-setting effects and same-target authentication are independent.
The approved evidence interpretation may include the original password,
current session, delegated authorization or a sufficiently strong recovery
factor. A request field declaring itself authenticated is not evidence. -/
namespace CWE

structure PasswordSetting (Site : Type u) (Identity : Type v) (Evidence : Type w) where
  authentication : Authentication Site Identity Evidence
  target : Site → Identity
  feasible : Site → Prop
  changed : Site → Prop

abbrev PasswordSetting.Verified (m : PasswordSetting Site Identity Evidence) (site : Site) : Prop :=
  m.authentication.claimed site = some (m.target site) ∧
    m.authentication.supports site (m.authentication.evidence site) (m.target site)

abbrev PasswordSetting.Applies (m : PasswordSetting Site Identity Evidence) (site : Site) : Prop :=
  m.authentication.inScope site ∧ m.authentication.reached site ∧ m.feasible site

theorem passwordSetting_sound_enforced_verified
    {m : PasswordSetting Site Identity Evidence} {site}
    (sameTarget : m.authentication.claimed site = some (m.target site))
    (sound : m.authentication.CheckSufficient site)
    (enforced : m.changed site → m.authentication.check site = some true)
    (changed : m.changed site) : m.Verified site := by
  rcases Decision.sound_accepted_implies_property sound (enforced changed) with ⟨identity, claim, supported⟩
  have same : identity = m.target site := Option.some.inj (claim.symm.trans sameTarget)
  exact ⟨sameTarget, same ▸ supported⟩

end CWE
