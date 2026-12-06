import Vulnology.CWE.PasswordConfigurationBridges

namespace VulnologyTests.Proofs.PasswordConfigurationBridges

theorem case_13_to_260_refinement : (
open CWE in ∀ {Occurrence Information Carrier Resource Channel Actor : Type} {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {frameworks : PasswordConfigurationFrameworks Occurrence Resource}
    {exposure : PasswordConfigurationExposure Occurrence Information Resource Actor} {occurrence}
    (reader : ∀ carrier resource, m.PlaintextAt occurrence carrier resource →
      ∃ actor, exposure.mightRead occurrence actor resource ∧
        ¬ exposure.knowsBefore occurrence actor (m.passwords.handling.information occurrence))
    (bad : AspNetPlaintextPasswordInConfiguration m frameworks occurrence),
  PasswordInConfigurationFile m exposure occurrence
) :=
@CWE.aspNetConfiguration_with_potential_reader_implies_passwordInConfiguration

theorem case_555_to_260_refinement : (
open CWE in ∀ {Occurrence Information Carrier Resource Channel Actor : Type} {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {frameworks : PasswordConfigurationFrameworks Occurrence Resource}
    {exposure : PasswordConfigurationExposure Occurrence Information Resource Actor} {occurrence}
    (reader : ∀ carrier resource, m.PlaintextAt occurrence carrier resource →
      ∃ actor, exposure.mightRead occurrence actor resource ∧
        ¬ exposure.knowsBefore occurrence actor (m.passwords.handling.information occurrence))
    (bad : J2EEPlaintextPasswordInConfiguration m frameworks occurrence),
  PasswordInConfigurationFile m exposure occurrence
) :=
@CWE.j2eeConfiguration_with_potential_reader_implies_passwordInConfiguration

theorem case_258_to_521_refinement : (
open CWE in ∀ {Occurrence Information Carrier Resource Channel : Type} {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
    {values : PasswordByteValues Information}
    {requirements : PasswordRequirements Occurrence (List Nat)} {occurrence}
    (applies : requirements.inScope occurrence ∧ requirements.reached occurrence ∧ requirements.required occurrence)
    (eligible : requirements.eligible occurrence (values.bytes (m.passwords.handling.information occurrence)))
    (accepted : requirements.allows occurrence (values.bytes (m.passwords.handling.information occurrence)) = true)
    (weakEmpty : ¬ requirements.strong occurrence [])
    (bad : EmptyPasswordInConfigurationFile m values occurrence),
  WeakPasswordRequirements requirements occurrence
) :=
@CWE.emptyConfiguration_with_effective_requirements_implies_weakRequirements

theorem case_260_to_522_refinement : (
open CWE in ∀ {Occurrence Information Carrier Resource Channel Actor : Type} {m : PasswordConfiguration Occurrence Information Carrier Resource Channel}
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
    (bad : PasswordInConfigurationFile m exposure occurrence),
  InsufficientlyProtectedCredentials credentials occurrence
) :=
@CWE.passwordInConfiguration_with_unauthorized_recovery_implies_insufficientCredentials

end VulnologyTests.Proofs.PasswordConfigurationBridges
