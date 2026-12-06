import Vulnology.CWE.StorageMediumModel

/-! Password-bearing configuration files over the existing storage boundary.
Configuration role, potential access, prior knowledge, framework roles and exact
password bytes are independently approved interpretations. Source admission must
reject unknown applicable metadata; these interfaces provide no default value. -/
namespace CWE

structure PasswordConfiguration (Occurrence Information Carrier Resource Channel : Type) where
  passwords : StoredPasswords Occurrence Information Carrier Resource Channel
  configurationFile : Occurrence → Resource → Prop

/-- The same actual carrier/resource contains the password for this occurrence.
A filename, another same-value file or an unused literal supplies no role. -/
abbrev PasswordConfiguration.ConfiguredAt
    (m : PasswordConfiguration Occurrence Information Carrier Resource Channel)
    (occurrence : Occurrence) (carrier : Carrier) (resource : Resource) : Prop :=
  m.passwords.password (m.passwords.handling.information occurrence) ∧
    m.passwords.handling.Present occurrence carrier (.stored resource) ∧
    m.configurationFile occurrence resource

abbrev PasswordConfiguration.PlaintextAt
    (m : PasswordConfiguration Occurrence Information Carrier Resource Channel)
    (occurrence : Occurrence) (carrier : Carrier) (resource : Resource) : Prop :=
  m.ConfiguredAt occurrence carrier resource ∧
    m.passwords.handling.cleartext carrier (m.passwords.handling.information occurrence)

abbrev PlaintextPasswordConfiguration
    (m : PasswordConfiguration Occurrence Information Carrier Resource Channel)
    (occurrence : Occurrence) : Prop :=
  ∃ carrier resource, m.PlaintextAt occurrence carrier resource

structure PasswordConfigurationExposure (Occurrence Information Resource Actor : Type) where
  mightRead : Occurrence → Actor → Resource → Prop
  knowsBefore : Occurrence → Actor → Information → Prop

/-- Actual framework roles are independent, so a multi-component product need
not choose a single exclusive framework. Language/file extensions are not roles. -/
structure PasswordConfigurationFrameworks (Occurrence Resource : Type) where
  aspNet : Occurrence → Resource → Prop
  j2ee : Occurrence → Resource → Prop

/-- Exact approved value bytes, not a Nat handle or provenance label. There is
no unknown/absent-to-empty conversion. A source model may supply this total
interpretation only after validating every password value it actually uses. -/
structure PasswordByteValues (Information : Type) where
  bytes : Information → List Nat

theorem plaintextConfiguration_implies_plaintextPasswordStorage
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel} {occurrence}
    (bad : PlaintextPasswordConfiguration m occurrence) :
    PlaintextPasswordStorage m.passwords occurrence := by
  obtain ⟨carrier, resource, configured, plaintext⟩ := bad
  exact ⟨configured.1, resource, carrier, configured.2.1, plaintext⟩

end CWE
