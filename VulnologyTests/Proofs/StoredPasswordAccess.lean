import Vulnology.CWE.StoredPasswordAccess

namespace VulnologyTests.Proofs.StoredPasswordAccess

theorem case_256_to_522_access_to_the_stored_password : (
open CWE in
∀ {O I C R T A : Type} {p : StoredPasswords O I C R T} {m : CredentialProtection O I C R T A} {occurrence}
    (same : p.handling = m.disclosure.handling)
    (child : PlaintextPasswordStorage p occurrence)
    (credential : p.password (p.handling.information occurrence) →
      m.authenticationCredential (p.handling.information occurrence))
    (access : ∀ resource carrier, p.handling.Present occurrence carrier (.stored resource) →
      p.handling.cleartext carrier (p.handling.information occurrence) →
      ∃ actor, ¬ m.disclosure.authorized actor (p.handling.information occurrence) ∧
        m.disclosure.canObserve actor (.stored resource) carrier ∧
        m.disclosure.canRecover actor carrier (p.handling.information occurrence)),
  InsufficientlyProtectedCredentials m occurrence
) :=
@CWE.clearStoredPassword_with_reader_is_insufficient

end VulnologyTests.Proofs.StoredPasswordAccess
