import Vulnology.CWE.CookieSecurity

/-! CWE-614, Variant, Draft. A sensitive cookie in an HTTPS session lacks
Secure. Neither an HTTP leak nor a completed sniffing attack is required. -/
namespace CWE

abbrev SensitiveHttpsCookieWithoutSecure
    (m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite) (occurrence : Occurrence) : Prop :=
  ∃ event, m.SensitiveUse occurrence event ∧ m.httpsSession event.request event.context ∧ event.attributes.secure = false

theorem secureSensitiveHttpsCookies_excludes_614
    {m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite} {occurrence}
    (secure : ∀ event, m.SensitiveUse occurrence event → m.httpsSession event.request event.context → event.attributes.secure = true) :
    ¬ SensitiveHttpsCookieWithoutSecure m occurrence := by
  rintro ⟨event, used, https, missing⟩
  have set := secure event used https
  rw [missing] at set
  cases set

end CWE
