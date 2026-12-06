import Vulnology.CWE.DataProtectionModel
import Vulnology.CWE.PasswordEncoding

namespace CWE.PasswordEncoding

/-- Transfer a weak encoding to CWE-522 only when the same credential-bearing
output is obtainable and recoverable by an unauthorized actor at this boundary. -/
theorem exposed_credential {O I C S M R Ch A : Type}
    {e : PasswordEncoding O I C S M} {c : CredentialProtection O I C R Ch A} {o actor location}
    (same : c.disclosure.handling.information o = e.coding.representation.transformation.input o)
    (credential : ∀ i, e.password i → c.authenticationCredential i)
    (present : c.disclosure.handling.Present o (e.coding.representation.transformation.output o).1 location)
    (denied : ¬ c.disclosure.authorized actor (e.coding.representation.transformation.input o))
    (observe : c.disclosure.canObserve actor location (e.coding.representation.transformation.output o).1)
    (readable : e.weakOrTrivial o (e.coding.representation.transformation.output o).2
      (e.coding.representation.transformation.output o).1 →
      c.disclosure.canRecover actor (e.coding.representation.transformation.output o).1
        (e.coding.representation.transformation.input o))
    (weak : WeakPasswordEncoding e o) : InsufficientlyProtectedCredentials c o := by
  obtain ⟨_, _, _, password, mechanism⟩ := weak
  unfold InsufficientlyProtectedCredentials
  rw [same]
  exact ⟨credential _ password, _, location, actor, present, denied, observe, readable mechanism⟩

end CWE.PasswordEncoding
