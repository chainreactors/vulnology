import Vulnology.CWE.AuthenticationModel
import Vulnology.CWE.PasswordSetting

/-! CWE-620, Base, Draft. Missing original-password input is not a defect when
another approved same-target authentication authorizes the setting effect.
An unverified reset in a forgotten-password mechanism may also satisfy CWE-640;
the sibling entries are not mutually exclusive. -/
namespace CWE

abbrev UnverifiedPasswordChange (m : PasswordSetting Site Identity Evidence) (site : Site) : Prop :=
  m.Applies site ∧ m.changed site ∧ ¬ m.Verified site

theorem verifiedSetting_excludes_unverifiedPasswordChange
    {m : PasswordSetting Site Identity Evidence} {site}
    (verified : m.changed site → m.Verified site) : ¬ UnverifiedPasswordChange m site :=
  fun attack => attack.2.2 (verified attack.2.1)

end CWE
