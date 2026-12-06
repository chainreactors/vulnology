import Vulnology.CWE.UntrustedSecurityInputModel

namespace VulnologyTests.Proofs.UntrustedSecurityInputModel

theorem case_784_to_807_refinement : (
open CWE in ∀ {Site : Type} {Field : Type} {Value : Type}
  {Actor : Type} {Cookie : Type} {User : Type} {Target : Type}
  {m : CookieSecurityDecision Site Field Value Actor Cookie User Target} {site : Site},
  RelianceOnCookiesWithoutValidation m site → RelianceOnUntrustedInputs m.security site
) :=
@CWE.cookieReliance_supplies_untrustedInputWitness

end VulnologyTests.Proofs.UntrustedSecurityInputModel
