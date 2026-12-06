import VulnologyTests.Assert
import VulnologyExamples.PasswordConfigurationExamples

namespace VulnologyTests.Rejections.PasswordConfigurationExamples

-- password-config-known-reader-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in PasswordInConfigurationFile (configuration raw 0) allKnown ()
) :=
CWE.PasswordConfigurationExamples.potential_reader_without_read_execution

-- password-config-generic-configuration-as-aspnet-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in AspNetPlaintextPasswordInConfiguration (configuration raw 0) genericJava ()
) :=
CWE.PasswordConfigurationExamples.aspNet_actual_plaintext

-- password-config-generic-configuration-as-j2ee-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in J2EEPlaintextPasswordInConfiguration (configuration raw 0) genericJava ()
) :=
CWE.PasswordConfigurationExamples.j2ee_actual_plaintext

-- password-config-absent-as-empty-overclaim
expect_proof_error
example : (
open CWE CWE.DataProtectionProtocol CWE.PasswordConfigurationExamples in EmptyPasswordInConfigurationFile noPassword byteValues ()
) :=
CWE.PasswordConfigurationExamples.empty_bytes_at_a_nonzero_identity

end VulnologyTests.Rejections.PasswordConfigurationExamples
