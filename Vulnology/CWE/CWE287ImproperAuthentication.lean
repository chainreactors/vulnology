import Vulnology.CWE.Decision
import Vulnology.CWE.Authentication

/-! CWE-287, Class. At a required identity-establishment site a claimed
identity has no authentication check, or is accepted without sufficient proof.
A performed rejection does not establish any identity and is not a bypass.
False rejection/completeness defects remain distinct from this assurance claim. -/
namespace CWE

abbrev ImproperAuthentication (m : Authentication Site Identity Evidence) (site : Site) : Prop :=
  m.Applies site ∧ ¬ m.CheckSufficient site

theorem sufficientAuthentication_excludes_improperAuthentication
    {m : Authentication Site Identity Evidence} {site} (sufficient : m.CheckSufficient site) :
    ¬ ImproperAuthentication m site := fun h => h.2 sufficient

end CWE
