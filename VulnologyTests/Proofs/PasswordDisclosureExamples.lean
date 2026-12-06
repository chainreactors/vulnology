import VulnologyExamples.PasswordDisclosureExamples

namespace VulnologyTests.Proofs.PasswordDisclosureExamples

theorem case_257_recovery_unauthorized_parent : (
open CWE in ∀ {O I C R Ch A P E : Type}
    {r : StoredPasswordRecovery O I C R Ch A P E} {c : CredentialProtection O I C R Ch A}
    {o carrier resource actor plan},
    c.disclosure.handling = r.passwords.handling →
    c.authenticationCredential (r.passwords.handling.information o) →
    ¬ c.disclosure.authorized actor (r.passwords.handling.information o) →
    c.disclosure.canObserve actor (.stored resource) carrier →
    (r.produces o actor plan = .ok (some (r.passwords.handling.information o)) →
      c.disclosure.canRecover actor carrier (r.passwords.handling.information o)) →
    r.RecoveryAt o carrier resource actor plan → InsufficientlyProtectedCredentials c o
) :=
CWE.recoveredStoredPassword_with_same_unauthorized_observation_implies_insufficientCredentials

theorem case_257_administrator_only_boundary : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in RecoverablePasswordStorage (directModel (.idealSealed 50) storedRequest true (some [(9, 50)]) 1) () ∧
    ¬ InsufficientlyProtectedCredentials (credentials (representedOutput (.idealSealed 50)) storedRequest) ()
) :=
CWE.PasswordDisclosureExamples.administrator_only

theorem case_261_no_reader_boundary : (
open CWE CWE.DataProtectionProtocol CWE.PasswordRepresentationProtocol CWE.PasswordRepresentationExamples in let r := {storedRequest with observable := []}
    WeakPasswordEncoding (encodingModel publicEncodingRequest) () ∧
      artifact (representedOutput .publicEncoding r) = some ((encode r.information .publicEncoding).1, r.location) ∧
      ¬ InsufficientlyProtectedCredentials (credentials (representedOutput .publicEncoding) r) ()
) :=
CWE.PasswordDisclosureExamples.encoded_without_reader

end VulnologyTests.Proofs.PasswordDisclosureExamples
