import Vulnology.CWE.PasswordEntry
import Vulnology.CWE.DataProtectionModel

namespace CWE.PasswordEntry

theorem exposed {O I C R Ch A : Type} (e : PasswordEntry I C)
    (c : CredentialProtection O I C R Ch A) (o : O) (actor : A) (location : DataLocation R Ch)
    (same : c.disclosure.handling.information o = e.information)
    (credential : e.isPassword = true → c.authenticationCredential e.information)
    (present : c.disclosure.handling.Present o e.display location)
    (denied : ¬ c.disclosure.authorized actor e.information)
    (observes : c.disclosure.canObserve actor location e.display)
    (recovers : e.duringEntry = some .literal → c.disclosure.canRecover actor e.display e.information)
    (h : MissingPasswordFieldMasking e) : InsufficientlyProtectedCredentials c o := by
  unfold InsufficientlyProtectedCredentials
  rw [same]
  exact ⟨credential h.1, e.display, location, actor, present, denied, observes, recovers h.2⟩

theorem authorized_screen {O I C R Ch A : Type} (c : CredentialProtection O I C R Ch A)
    (o : O) (screen : C) (authorized : ∀ a, c.disclosure.authorized a (c.disclosure.handling.information o)) :
    MissingPasswordFieldMasking ⟨c.disclosure.handling.information o, screen, true, some .literal⟩ ∧
      ¬ InsufficientlyProtectedCredentials c o :=
  ⟨⟨rfl, rfl⟩, noUnauthorizedRecovery_excludes_insufficientCredentialProtection
    (fun _ _ actor _ _ _ => authorized actor)⟩

end CWE.PasswordEntry
