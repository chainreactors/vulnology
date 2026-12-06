import Vulnology.CWE.StorageMediumModel

namespace CWE

theorem clearStoredPassword_with_reader_is_insufficient
    {p : StoredPasswords O I C R T} {m : CredentialProtection O I C R T A} {occurrence}
    (same : p.handling = m.disclosure.handling)
    (child : PlaintextPasswordStorage p occurrence)
    (credential : p.password (p.handling.information occurrence) →
      m.authenticationCredential (p.handling.information occurrence))
    (access : ∀ resource carrier, p.handling.Present occurrence carrier (.stored resource) →
      p.handling.cleartext carrier (p.handling.information occurrence) →
      ∃ actor, ¬ m.disclosure.authorized actor (p.handling.information occurrence) ∧
        m.disclosure.canObserve actor (.stored resource) carrier ∧
        m.disclosure.canRecover actor carrier (p.handling.information occurrence)) :
    InsufficientlyProtectedCredentials m occurrence := by
  obtain ⟨password, resource, carrier, present, clear⟩ := child
  obtain ⟨actor, outside, observable, recoverable⟩ := access resource carrier present clear
  rw [InsufficientlyProtectedCredentials, ← same]
  exact ⟨credential password, carrier, .stored resource, actor, present, outside, observable, recoverable⟩

end CWE
