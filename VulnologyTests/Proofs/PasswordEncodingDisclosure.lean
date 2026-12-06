import Vulnology.CWE.PasswordEncodingDisclosure

namespace VulnologyTests.Proofs.PasswordEncodingDisclosure

theorem case_261_encoding_unauthorized_parent : (
open CWE in ∀ {O I C S M R Ch A : Type}
    {e : PasswordEncoding O I C S M} {c : CredentialProtection O I C R Ch A} {o actor location},
    let t := e.coding.representation.transformation
    c.disclosure.handling.information o = t.input o →
    (∀ i, e.password i → c.authenticationCredential i) →
    c.disclosure.handling.Present o (t.output o).1 location →
    ¬ c.disclosure.authorized actor (t.input o) →
    c.disclosure.canObserve actor location (t.output o).1 →
    (e.weakOrTrivial o (t.output o).2 (t.output o).1 → c.disclosure.canRecover actor (t.output o).1 (t.input o)) →
    WeakPasswordEncoding e o → InsufficientlyProtectedCredentials c o
) :=
CWE.PasswordEncoding.exposed_credential

end VulnologyTests.Proofs.PasswordEncodingDisclosure
