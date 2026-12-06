import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.PasswordConfigurationModel

/-! CWE-260, Base / Incomplete. The configuration file might be accessible to
an actor who did not know this password. Actual reading, recovery, login or
compromise is not required. The original definition does not require cleartext. -/
namespace CWE

abbrev PasswordInConfigurationFile
    (m : PasswordConfiguration Occurrence Information Carrier Resource Channel)
    (exposure : PasswordConfigurationExposure Occurrence Information Resource Actor)
    (occurrence : Occurrence) : Prop :=
  ∃ carrier resource actor, m.ConfiguredAt occurrence carrier resource ∧
    exposure.mightRead occurrence actor resource ∧
    ¬ exposure.knowsBefore occurrence actor (m.passwords.handling.information occurrence)

theorem knownToEveryPotentialReader_excludes_passwordInConfiguration
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {exposure : PasswordConfigurationExposure Occurrence Information Resource Actor} {occurrence}
    (known : ∀ carrier resource actor, m.ConfiguredAt occurrence carrier resource →
      exposure.mightRead occurrence actor resource →
      exposure.knowsBefore occurrence actor (m.passwords.handling.information occurrence)) :
    ¬ PasswordInConfigurationFile m exposure occurrence := by
  rintro ⟨carrier, resource, actor, configured, readable, unknown⟩
  exact unknown (known carrier resource actor configured readable)

end CWE
