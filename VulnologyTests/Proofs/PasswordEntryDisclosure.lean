import Vulnology.CWE.PasswordEntryDisclosure

namespace VulnologyTests.Proofs.PasswordEntryDisclosure

theorem case_549_exposed : (
open CWE in ∀ {O I C R Ch A : Type} (e : PasswordEntry I C) (c : CredentialProtection O I C R Ch A) (o : O) (a : A) (l : DataLocation R Ch), c.disclosure.handling.information o = e.information → (e.isPassword = true → c.authenticationCredential e.information) → c.disclosure.handling.Present o e.display l → ¬ c.disclosure.authorized a e.information → c.disclosure.canObserve a l e.display → (e.duringEntry = some .literal → c.disclosure.canRecover a e.display e.information) → MissingPasswordFieldMasking e → InsufficientlyProtectedCredentials c o
) :=
@CWE.PasswordEntry.exposed

theorem case_549_authorized : (
open CWE in ∀ {O I C R Ch A : Type} (c : CredentialProtection O I C R Ch A) (o : O) (s : C), (∀ a, c.disclosure.authorized a (c.disclosure.handling.information o)) → MissingPasswordFieldMasking ⟨c.disclosure.handling.information o, s, true, some .literal⟩ ∧ ¬ InsufficientlyProtectedCredentials c o
) :=
@CWE.PasswordEntry.authorized_screen

end VulnologyTests.Proofs.PasswordEntryDisclosure
