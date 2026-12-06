import VulnologyTests.Assert
import VulnologyExamples.CredentialExpirationExamples

namespace VulnologyTests.Rejections.CredentialExpirationExamples

-- 1469-skipped-safe-overclaim
expect_proof_error
example : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ¬ ImproperCheckForCredentialExpiration (model (known .token) skipped) ()
) :=
CWE.CredentialExpirationExamples.checked_is_not_1469 .token

-- 1469-reported-safe-overclaim
expect_proof_error
example : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ¬ ImproperCheckForCredentialExpiration (model (known .token) reported) ()
) :=
CWE.CredentialExpirationExamples.checked_is_not_1469 .token

-- 1469-other-credential-safe-overclaim
expect_proof_error
example : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ¬ ImproperCheckForCredentialExpiration (model (known .token) (inspected other false)) ()
) :=
CWE.CredentialExpirationExamples.checked_is_not_1469 .token

-- 1469-ignored-check-is-missing-overclaim
expect_proof_error
example : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in ImproperCheckForCredentialExpiration (model (known .token) (inspected (known .token) true)) ()
) :=
CWE.CredentialExpirationExamples.skipped_is_1469 .token

-- 1469-unknown-expiration-is-never-overclaim
expect_proof_error
example : (
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in admit ⟨some [(key, ⟨.token, none⟩)], none⟩ request = .ok perpetualKnown
) :=
open CWE CWE.CredentialExpirationInput CWE.CredentialExpirationRuntime CWE.CredentialExpirationInterpretation CWE.CredentialExpirationExamples in by rfl

end VulnologyTests.Rejections.CredentialExpirationExamples
