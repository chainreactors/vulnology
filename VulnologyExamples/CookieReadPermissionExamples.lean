import Vulnology.CWE.CookieReadPermissions
import VulnologyExamples.CookieSecurityExamples

namespace CWE.CookieSecurity.ReadAssignmentExamples

open CookieSecurityExamples CookieSecurityProtocol

abbrev cookie := model withoutHttpOnly configured
abbrev issued := eventOf configured { attributes with httpOnly := false }

def assignment (record : Option (CookieEvent Nat Nat Nat Nat SameSite)) (critical allow : Bool) :
    ReadAssignment Unit Nat Nat Nat Nat SameSite Bool where
  target _ := configured.cookie
  installed _ event := record = some event
  critical target := target = configured.cookie ∧ critical = true
  scriptAccess _ actor target := actor = false ∧ target = configured.cookie
  intended _ actor target := actor = true ∨ target ≠ configured.cookie ∨ allow = true

theorem installedGrant :
    SensitiveCookieWithoutHttpOnly cookie () ∧
      IncorrectCriticalResourcePermissions (cookie.readPermissions (assignment (some issued) true false)) () := by
  refine ⟨missing_httpOnly, cookieSettingGrantsUnintendedRead missing_httpOnly ?_⟩
  intro event use _
  have observed : some issued = some event := use.1.2.2.1
  obtain rfl := Option.some.inj observed
  exact ⟨rfl, rfl, ⟨rfl, rfl⟩, false, ⟨rfl, rfl⟩, by
    change ¬ (false = true ∨ configured.cookie ≠ configured.cookie ∨ false = true)
    decide⟩

theorem noInstallation :
    SensitiveCookieWithoutHttpOnly cookie () ∧
      ¬ IncorrectCriticalResourcePermissions (cookie.readPermissions (assignment none true false)) () := by
  refine ⟨missing_httpOnly, ?_⟩
  rintro ⟨_, ⟨_, _, _, installed⟩, _⟩
  cases installed

theorem noncriticalTarget :
    SensitiveCookieWithoutHttpOnly cookie () ∧
      ¬ IncorrectCriticalResourcePermissions (cookie.readPermissions (assignment (some issued) false false)) () := by
  refine ⟨missing_httpOnly, ?_⟩
  rintro ⟨_, _, ⟨_, impossible⟩, _⟩
  cases impossible

theorem approvedRead :
    SensitiveCookieWithoutHttpOnly cookie () ∧
      ¬ IncorrectCriticalResourcePermissions (cookie.readPermissions (assignment (some issued) true true)) () := by
  refine ⟨missing_httpOnly, intendedGrants_exclude_criticalPermissionFailure ?_⟩
  exact fun _ _ _ => Or.inr (Or.inr rfl)

end CWE.CookieSecurity.ReadAssignmentExamples
