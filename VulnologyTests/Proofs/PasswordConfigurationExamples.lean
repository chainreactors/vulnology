import VulnologyExamples.PasswordConfigurationExamples

namespace VulnologyTests.Proofs.PasswordConfigurationExamples

theorem password_config_potential_reader_without_read_execution : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in PasswordInConfigurationFile (configuration raw 0) exposure ()
) :=
CWE.PasswordConfigurationExamples.potential_reader_without_read_execution

theorem password_config_every_potential_reader_already_knows : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ PasswordInConfigurationFile (configuration raw 0) allKnown ()
) :=
CWE.PasswordConfigurationExamples.every_potential_reader_already_knows

theorem password_config_aspNet_actual_plaintext : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in AspNetPlaintextPasswordInConfiguration (configuration raw 0) aspNet ()
) :=
CWE.PasswordConfigurationExamples.aspNet_actual_plaintext

theorem password_config_j2ee_actual_plaintext : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in J2EEPlaintextPasswordInConfiguration (configuration raw 0) j2ee ()
) :=
CWE.PasswordConfigurationExamples.j2ee_actual_plaintext

theorem password_config_aspNet_does_not_require_a_potential_reader : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in AspNetPlaintextPasswordInConfiguration (configuration raw 0) aspNet () ∧
      ¬ PasswordInConfigurationFile (configuration raw 0) noReader ()
) :=
CWE.PasswordConfigurationExamples.aspNet_does_not_require_a_potential_reader

theorem password_config_j2ee_does_not_require_a_potential_reader : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in J2EEPlaintextPasswordInConfiguration (configuration raw 0) j2ee () ∧
      ¬ PasswordInConfigurationFile (configuration raw 0) noReader ()
) :=
CWE.PasswordConfigurationExamples.j2ee_does_not_require_a_potential_reader

theorem password_config_aspNet_with_an_explicit_reader_is_260 : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in PasswordInConfigurationFile (configuration raw 0) exposure ()
) :=
CWE.PasswordConfigurationExamples.aspNet_with_an_explicit_reader_is_260

theorem password_config_j2ee_with_an_explicit_reader_is_260 : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in PasswordInConfigurationFile (configuration raw 0) exposure ()
) :=
CWE.PasswordConfigurationExamples.j2ee_with_an_explicit_reader_is_260

theorem password_config_generic_java_is_not_j2ee : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ J2EEPlaintextPasswordInConfiguration (configuration raw 0) genericJava ()
) :=
CWE.PasswordConfigurationExamples.generic_java_is_not_j2ee

theorem password_config_generic_configuration_is_not_aspNet : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ AspNetPlaintextPasswordInConfiguration (configuration raw 0) genericJava ()
) :=
CWE.PasswordConfigurationExamples.generic_configuration_is_not_aspNet

theorem password_config_framework_role_for_another_file_is_insufficient : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ AspNetPlaintextPasswordInConfiguration (configuration raw 0)
      { aspNet := fun _ resource => resource = 4, j2ee := fun _ _ => False } ()
) :=
CWE.PasswordConfigurationExamples.framework_role_for_another_file_is_insufficient

theorem password_config_plaintext_variants_reuse_password_storage : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in PlaintextPasswordStorage (configuration raw 0).passwords ()
) :=
CWE.PasswordConfigurationExamples.plaintext_variants_reuse_password_storage

theorem password_config_sealed_still_has_an_ignorant_potential_reader : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in PasswordInConfigurationFile (configuration repaired 0) exposure ()
) :=
CWE.PasswordConfigurationExamples.sealed_still_has_an_ignorant_potential_reader

theorem password_config_sealed_excludes_both_plaintext_variants : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ AspNetPlaintextPasswordInConfiguration (configuration repaired 0) aspNet () ∧
      ¬ J2EEPlaintextPasswordInConfiguration (configuration repaired 0) j2ee ()
) :=
CWE.PasswordConfigurationExamples.sealed_excludes_both_plaintext_variants

theorem password_config_sealed_configuration_is_not_insufficient_credentials : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ InsufficientlyProtectedCredentials (credentials repaired (request 0)) ()
) :=
CWE.PasswordConfigurationExamples.sealed_configuration_is_not_insufficient_credentials

theorem password_config_configuration_potential_access_does_not_imply_credential_recovery : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in PasswordInConfigurationFile (configuration repaired 0) exposure () ∧
      ¬ InsufficientlyProtectedCredentials (credentials repaired (request 0)) ()
) :=
CWE.PasswordConfigurationExamples.configuration_potential_access_does_not_imply_credential_recovery

theorem password_config_raw_configuration_with_explicit_recovery_is_522 : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in InsufficientlyProtectedCredentials (credentials raw (request 0)) ()
) :=
CWE.PasswordConfigurationExamples.raw_configuration_with_explicit_recovery_is_522

theorem password_config_empty_bytes_at_a_nonzero_identity : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in EmptyPasswordInConfigurationFile (configuration raw 7) byteValues ()
) :=
CWE.PasswordConfigurationExamples.empty_bytes_at_a_nonzero_identity

theorem password_config_zero_identity_is_not_an_empty_password : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ EmptyPasswordInConfigurationFile (configuration raw 0) byteValues ()
) :=
CWE.PasswordConfigurationExamples.zero_identity_is_not_an_empty_password

theorem password_config_nonempty_whitespace_is_not_an_empty_password : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ EmptyPasswordInConfigurationFile (configuration raw 0) ⟨fun _ => [32]⟩ ()
) :=
CWE.PasswordConfigurationExamples.nonempty_whitespace_is_not_an_empty_password

theorem password_config_known_absent_password_is_not_a_stored_empty_password : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ EmptyPasswordInConfigurationFile noPassword byteValues ()
) :=
CWE.PasswordConfigurationExamples.known_absent_password_is_not_a_stored_empty_password

theorem password_config_stored_nonconfiguration_excludes_all_four : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in ¬ PasswordInConfigurationFile notConfiguration exposure () ∧
      ¬ AspNetPlaintextPasswordInConfiguration notConfiguration aspNet () ∧
      ¬ J2EEPlaintextPasswordInConfiguration notConfiguration j2ee () ∧
      ¬ EmptyPasswordInConfigurationFile notConfiguration byteValues ()
) :=
CWE.PasswordConfigurationExamples.stored_nonconfiguration_excludes_all_four

theorem password_config_empty_configuration_with_accepted_requirements_is_521 : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in WeakPasswordRequirements weakRequirements ()
) :=
CWE.PasswordConfigurationExamples.empty_configuration_with_accepted_requirements_is_521

theorem password_config_empty_configuration_alone_does_not_imply_weak_requirements : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in EmptyPasswordInConfigurationFile (configuration raw 7) byteValues () ∧
      ¬ WeakPasswordRequirements { weakRequirements with required := fun _ => False } ()
) :=
CWE.PasswordConfigurationExamples.empty_configuration_alone_does_not_imply_weak_requirements

theorem case_256_and_522_readable_stored_password : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in
PlaintextPasswordStorage (configuration raw 0).passwords () ∧
  InsufficientlyProtectedCredentials (credentials raw (request 0)) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in
⟨plaintext_variants_reuse_password_storage, raw_configuration_with_explicit_recovery_is_522⟩

theorem case_256_plaintext_password_without_any_observer : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in
PlaintextPasswordStorage (configuration raw 0).passwords () ∧
  ¬ InsufficientlyProtectedCredentials (credentials raw { request 0 with observable := [] }) ()
) :=
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in
by
  refine ⟨plaintext_variants_reuse_password_storage, ?_⟩
  rintro ⟨_, _, _, _, _, _, observed, _⟩
  exact List.not_mem_nil observed.1

end VulnologyTests.Proofs.PasswordConfigurationExamples
