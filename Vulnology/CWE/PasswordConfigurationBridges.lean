import Vulnology.Mod.PasswordConfigurationModel
import Vulnology.CWE.PasswordRequirementModel

/-! Explicit semantic bridges. Catalogue ChildOf relationships supply none
of the access, knowledge, credential or requirements evidence quantified here. -/
namespace CWE

theorem plaintextConfiguration_with_potential_reader_implies_passwordInConfiguration
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {exposure : PasswordConfigurationExposure Occurrence Information Resource Actor} {occurrence}
    (reader : ∀ carrier resource, m.PlaintextAt occurrence carrier resource →
      ∃ actor, exposure.mightRead occurrence actor resource ∧
        ¬ exposure.knowsBefore occurrence actor (m.passwords.handling.information occurrence))
    (bad : PlaintextPasswordConfiguration m occurrence) :
    PasswordInConfigurationFile m exposure occurrence := by
  obtain ⟨carrier, resource, plaintext⟩ := bad
  obtain ⟨actor, readable, unknown⟩ := reader carrier resource plaintext
  exact ⟨carrier, resource, actor, plaintext.1, readable, unknown⟩

theorem aspNetConfiguration_with_potential_reader_implies_passwordInConfiguration
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {frameworks : PasswordConfigurationFrameworks Occurrence Resource}
    {exposure : PasswordConfigurationExposure Occurrence Information Resource Actor} {occurrence}
    (reader : ∀ carrier resource, m.PlaintextAt occurrence carrier resource →
      ∃ actor, exposure.mightRead occurrence actor resource ∧
        ¬ exposure.knowsBefore occurrence actor (m.passwords.handling.information occurrence))
    (bad : AspNetPlaintextPasswordInConfiguration m frameworks occurrence) :
    PasswordInConfigurationFile m exposure occurrence :=
  plaintextConfiguration_with_potential_reader_implies_passwordInConfiguration reader
    (aspNetConfiguration_implies_plaintextConfiguration bad)

theorem j2eeConfiguration_with_potential_reader_implies_passwordInConfiguration
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {frameworks : PasswordConfigurationFrameworks Occurrence Resource}
    {exposure : PasswordConfigurationExposure Occurrence Information Resource Actor} {occurrence}
    (reader : ∀ carrier resource, m.PlaintextAt occurrence carrier resource →
      ∃ actor, exposure.mightRead occurrence actor resource ∧
        ¬ exposure.knowsBefore occurrence actor (m.passwords.handling.information occurrence))
    (bad : J2EEPlaintextPasswordInConfiguration m frameworks occurrence) :
    PasswordInConfigurationFile m exposure occurrence :=
  plaintextConfiguration_with_potential_reader_implies_passwordInConfiguration reader
    (j2eeConfiguration_implies_plaintextConfiguration bad)

theorem passwordInConfiguration_with_unauthorized_recovery_implies_insufficientCredentials
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {exposure : PasswordConfigurationExposure Occurrence Information Resource Actor}
    {credentials : CredentialProtection Occurrence Information Carrier Resource Channel Actor} {occurrence}
    (same : credentials.disclosure.handling = m.passwords.handling)
    (credential : credentials.authenticationCredential (m.passwords.handling.information occurrence))
    (susceptible : ∀ carrier resource actor, m.ConfiguredAt occurrence carrier resource →
      exposure.mightRead occurrence actor resource →
      ¬ exposure.knowsBefore occurrence actor (m.passwords.handling.information occurrence) →
      ¬ credentials.disclosure.authorized actor (m.passwords.handling.information occurrence) ∧
        credentials.disclosure.canObserve actor (.stored resource) carrier ∧
        credentials.disclosure.canRecover actor carrier (m.passwords.handling.information occurrence))
    (bad : PasswordInConfigurationFile m exposure occurrence) :
    InsufficientlyProtectedCredentials credentials occurrence := by
  obtain ⟨carrier, resource, actor, configured, readable, unknown⟩ := bad
  obtain ⟨unauthorized, observes, recovers⟩ := susceptible carrier resource actor configured readable unknown
  rw [InsufficientlyProtectedCredentials, same]
  exact ⟨credential, carrier, .stored resource, actor, configured.2.1, unauthorized, observes, recovers⟩

theorem emptyConfiguration_with_effective_requirements_implies_weakRequirements
    {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {values : PasswordByteValues Information}
    {requirements : PasswordRequirements Occurrence (List Nat)} {occurrence}
    (applies : requirements.inScope occurrence ∧ requirements.reached occurrence ∧ requirements.required occurrence)
    (eligible : requirements.eligible occurrence (values.bytes (m.passwords.handling.information occurrence)))
    (accepted : requirements.allows occurrence (values.bytes (m.passwords.handling.information occurrence)) = true)
    (weakEmpty : ¬ requirements.strong occurrence [])
    (bad : EmptyPasswordInConfigurationFile m values occurrence) :
    WeakPasswordRequirements requirements occurrence := by
  obtain ⟨_, _, _, empty⟩ := bad
  rw [empty] at eligible accepted
  exact ⟨applies.1, applies.2.1, applies.2.2, [], eligible, accepted, weakEmpty⟩

end CWE
