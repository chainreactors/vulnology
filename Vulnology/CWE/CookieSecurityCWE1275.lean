import Vulnology.CWE.CookieSecurityCWE1004

/-! CWE-1275, Variant, Incomplete. Missing SameSite is distinct from an
explicit insecure value. Actual policy is approved for this context; Strict
is not imposed globally and None is not intrinsically an insecure value. -/
namespace CWE

abbrev SensitiveCookieWithImproperSameSite
    (m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite) (occurrence : Occurrence) : Prop :=
  ∃ event, m.SensitiveUse occurrence event ∧
    (event.attributes.sameSite = none ∨ ∃ value, event.attributes.sameSite = some value ∧ m.insecureSameSite event.context value)

theorem explicitSafeSameSite_excludes_1275
    {m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite} {occurrence}
    (secure : ∀ event, m.SensitiveUse occurrence event →
      ∃ value, event.attributes.sameSite = some value ∧ ¬ m.insecureSameSite event.context value) :
    ¬ SensitiveCookieWithImproperSameSite m occurrence := by
  rintro ⟨event, used, missing | ⟨value, selected, insecure⟩⟩
  · rcases secure event used with ⟨value, selected, _⟩
    rw [missing] at selected
    cases selected
  · rcases secure event used with ⟨safe, selectedSafe, notInsecure⟩
    have same := Option.some.inj (selected.symm.trans selectedSafe)
    exact notInsecure (same ▸ insecure)

end CWE
