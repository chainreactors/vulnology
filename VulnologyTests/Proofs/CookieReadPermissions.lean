import Vulnology.CWE.CookieReadPermissions

namespace VulnologyTests.Proofs.CookieReadPermissions

theorem case_1004_to_732_installed_attribute_grants_an_unintended_read : (
open CWE CWE.CookieSecurity in ∀ {O Request Cookie Context I SameSite Actor : Type}
      {m : CookieSecurity O Request Cookie Context I SameSite}
      {policy : ReadAssignment O Request Cookie Context I SameSite Actor} {o : O},
    SensitiveCookieWithoutHttpOnly m o →
    (∀ event, m.SensitiveUse o event → event.attributes.httpOnly = false → event.cookie = policy.target o ∧
      policy.installed o event ∧ policy.critical event.cookie ∧
      ∃ actor, policy.scriptAccess o actor event.cookie ∧ ¬ policy.intended o actor event.cookie) →
    IncorrectCriticalResourcePermissions (m.readPermissions policy) o
) :=
@CWE.CookieSecurity.cookieSettingGrantsUnintendedRead

end VulnologyTests.Proofs.CookieReadPermissions
