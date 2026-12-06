import Vulnology.CWE.ExpiredKeyUse

namespace VulnologyTests.Proofs.ExpiredKeyUse

theorem expired_key_past : (
open CWE CWE.ExpiredKeyUse in let o : Observation := ⟨41, (3, 7, 1), .cryptographicKey, true, (3, 7, 1), .bounded 7 .inclusive 8⟩; UseOfKeyPastExpiration o.use o.context o.occurrence o.selected
) :=
by exact (CWE.ExpiredKeyUse.Observation.violated_iff _).mp (by decide)

theorem expired_key_inclusive_equality : (
open CWE CWE.ExpiredKeyUse in let o : Observation := ⟨41, (3, 7, 1), .cryptographicKey, true, (3, 7, 1), .bounded 7 .inclusive 7⟩; ¬ UseOfKeyPastExpiration o.use o.context o.occurrence o.selected
) :=
by dsimp only; intro h; exact (by decide : CWE.ExpiredKeyUse.Observation.violated ⟨41, (3, 7, 1), .cryptographicKey, true, (3, 7, 1), .bounded 7 .inclusive 7⟩ ≠ true) ((CWE.ExpiredKeyUse.Observation.violated_iff _).mpr h)

theorem expired_key_exclusive_equality : (
open CWE CWE.ExpiredKeyUse in let o : Observation := ⟨41, (3, 7, 1), .cryptographicKey, true, (3, 7, 1), .bounded 7 .exclusive 7⟩; UseOfKeyPastExpiration o.use o.context o.occurrence o.selected
) :=
by exact (CWE.ExpiredKeyUse.Observation.violated_iff _).mp (by decide)

theorem expired_key_never : (
open CWE CWE.ExpiredKeyUse in let o : Observation := ⟨41, (3, 7, 1), .cryptographicKey, true, (3, 7, 1), .never⟩; ¬ UseOfKeyPastExpiration o.use o.context o.occurrence o.selected
) :=
by dsimp only; intro h; exact (by decide : CWE.ExpiredKeyUse.Observation.violated ⟨41, (3, 7, 1), .cryptographicKey, true, (3, 7, 1), .never⟩ ≠ true) ((CWE.ExpiredKeyUse.Observation.violated_iff _).mpr h)

theorem expired_key_unused : (
open CWE CWE.ExpiredKeyUse in let o : Observation := ⟨41, (3, 7, 1), .cryptographicKey, false, (3, 7, 1), .bounded 7 .inclusive 8⟩; ¬ UseOfKeyPastExpiration o.use o.context o.occurrence o.selected
) :=
by dsimp only; intro h; exact (by decide : CWE.ExpiredKeyUse.Observation.violated ⟨41, (3, 7, 1), .cryptographicKey, false, (3, 7, 1), .bounded 7 .inclusive 8⟩ ≠ true) ((CWE.ExpiredKeyUse.Observation.violated_iff _).mpr h)

theorem expired_key_password : (
open CWE CWE.ExpiredKeyUse in let o : Observation := ⟨41, (3, 7, 1), .password, true, (3, 7, 1), .bounded 7 .inclusive 8⟩; ¬ UseOfKeyPastExpiration o.use o.context o.occurrence o.selected
) :=
by dsimp only; intro h; exact (by decide : CWE.ExpiredKeyUse.Observation.violated ⟨41, (3, 7, 1), .password, true, (3, 7, 1), .bounded 7 .inclusive 8⟩ ≠ true) ((CWE.ExpiredKeyUse.Observation.violated_iff _).mpr h)

theorem expired_key_rotation : (
open CWE CWE.ExpiredKeyUse in let o : Observation := ⟨41, (3, 7, 1), .cryptographicKey, true, (3, 7, 2), .bounded 7 .inclusive 8⟩; ¬ UseOfKeyPastExpiration o.use o.context o.occurrence o.selected
) :=
by dsimp only; intro h; exact (by decide : CWE.ExpiredKeyUse.Observation.violated ⟨41, (3, 7, 1), .cryptographicKey, true, (3, 7, 2), .bounded 7 .inclusive 8⟩ ≠ true) ((CWE.ExpiredKeyUse.Observation.violated_iff _).mpr h)

theorem expired_key_parent : (
open CWE CWE.CredentialExpirationInput in ∀ (u : CredentialUse Nat Unit Key) (c : Nat → Key → Option ExpirationContext) (s : Nat) (k : Key) (h : ResourceHistory Key Nat), (u.Used s k → h.inScope k s ∧ h.operates k s) → (∀ v, c s k = some v → v.Expired → ∃ t, h.before t s ∧ h.expired k t) → UseOfKeyPastExpiration u c s k → OperationAfterRelease h k s
) :=
by intro u c s k h op exp wrong; exact CWE.expiredKeyUse_implies_operationAfterRelease h op exp wrong

theorem case_324_to_672_refinement : (
open CWE in ∀ {Site : Type} {Deployment : Type} {Key : Type}
  {use : CredentialUse Site Deployment Key}
  {context : Site → Key → Option CredentialExpirationInput.ExpirationContext} {site : Site} {key : Key}
  (history : ResourceHistory Key Site),
  (use.Used site key → history.inScope key site ∧ history.operates key site) →
    (∀ (valid : CredentialExpirationInput.ExpirationContext),
        context site key = Option.some valid →
          valid.Expired → ∃ prior, history.before prior site ∧ history.expired key prior) →
      UseOfKeyPastExpiration use context site key → OperationAfterRelease history key site
) :=
@CWE.expiredKeyUse_implies_operationAfterRelease

end VulnologyTests.Proofs.ExpiredKeyUse
