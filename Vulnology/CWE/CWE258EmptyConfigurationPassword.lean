import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.CWE555J2eeConfigurationPassword

/-! CWE-258, Variant / Incomplete. The configured password's exact value is
an empty string. A missing field, unavailable observation, NULL, opaque handle
zero or nonempty whitespace cannot be converted into this known byte value. -/
namespace CWE

abbrev EmptyPasswordInConfigurationFile
    (m : PasswordConfiguration Occurrence Information Carrier Resource Channel)
    (values : PasswordByteValues Information) (occurrence : Occurrence) : Prop :=
  ∃ carrier resource, m.ConfiguredAt occurrence carrier resource ∧
    values.bytes (m.passwords.handling.information occurrence) = []

theorem nonemptyActualPassword_excludes_emptyConfigurationPassword
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {values : PasswordByteValues Information} {occurrence}
    (nonempty : values.bytes (m.passwords.handling.information occurrence) ≠ []) :
    ¬ EmptyPasswordInConfigurationFile m values occurrence := by
  rintro ⟨_, _, _, empty⟩
  exact nonempty empty

end CWE
