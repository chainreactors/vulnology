import Vulnology.CWE.EncryptionStrengthRelations

namespace VulnologyTests.Proofs.EncryptionStrengthRelations

theorem case_326_directed_defense : (
open CWE in ∀ {O A D S L T C : Type} {m : EncryptionStrength O A D S L} {o} (p : Protection O T C) (t : T), InadequateEncryptionStrength m o → p.required o t → (∀ c, p.definedFor c t → p.applied c o → p.sufficient c o t → ∀ a d s l, m.Duty o a d s l → m.meets o d s l) → ProtectionMechanismFailure p o t
) :=
by intro O A D S L T C m o p t bad needed enough; exact CWE.EncryptionStrength.protection p t bad needed enough

theorem case_326_effective_other_control : (
open CWE in ∀ {O A D S L : Type} {m : EncryptionStrength O A D S L} {o}, InadequateEncryptionStrength m o → ∃ p : Protection O Unit Unit, InadequateEncryptionStrength m o ∧ p.required o () ∧ ¬ ProtectionMechanismFailure p o ()
) :=
by intro O A D S L m o h; exact CWE.EncryptionStrength.alternate_control h

theorem case_328_dependent_encryption_strength : (
open CWE in ∀ {O A D S L U H R : Type} {h : HashSecurity U H R} {u hash}, UseOfWeakHash h u hash → ∀ {m : EncryptionStrength O A D S L} {o a d s l}, m.Duty o a d s l → ∀ (component : S → H → Prop), component s hash → (∀ k, component s k → h.used u k → ∀ p, h.expected u p → m.meets o d s l → ¬ h.Attainable u k p) → InadequateEncryptionStrength m o
) :=
by intro O A D S L U H R h u hash weak m o a d s l duty component selected needed; exact CWE.EncryptionStrength.hash_component weak duty component selected needed

theorem case_328_stored_digest_without_encryption : (
open CWE in ∀ {U H R : Type} {h : HashSecurity U H R} {u hash}, UseOfWeakHash h u hash → ∃ m : EncryptionStrength Unit Unit Unit Unit Unit, UseOfWeakHash h u hash ∧ m.stored () () ∧ m.content.SensitiveAt () () () ∧ ¬ InadequateEncryptionStrength m ()
) :=
by intro U H R h u hash weak; exact CWE.EncryptionStrength.stored_digest_alone weak

end VulnologyTests.Proofs.EncryptionStrengthRelations
