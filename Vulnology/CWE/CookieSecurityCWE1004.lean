import Vulnology.CWE.CookieSecurityCWE614

/-! CWE-1004, Variant, Incomplete. Actual sensitive-information cookie use
without HttpOnly. An existing XSS exploit is not an applicability premise. -/
namespace CWE

abbrev SensitiveCookieWithoutHttpOnly
    (m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite) (occurrence : Occurrence) : Prop :=
  ∃ event, m.SensitiveUse occurrence event ∧ event.attributes.httpOnly = false

theorem httpOnlySensitiveCookies_excludes_1004
    {m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite} {occurrence}
    (secure : ∀ event, m.SensitiveUse occurrence event → event.attributes.httpOnly = true) :
    ¬ SensitiveCookieWithoutHttpOnly m occurrence := by
  rintro ⟨event, used, missing⟩
  have set := secure event used
  rw [missing] at set
  cases set

end CWE
