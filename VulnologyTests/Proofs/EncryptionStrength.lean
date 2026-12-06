import Vulnology.CWE.EncryptionStrength

namespace VulnologyTests.Proofs.EncryptionStrength

theorem case_326_adequate_level : (
open CWE in ∀ {O A D S L : Type} {m : EncryptionStrength O A D S L} {o}, (∀ a d s l, m.Duty o a d s l → m.meets o d s l) → ¬ InadequateEncryptionStrength m o
) :=
by intro O A D S L m o h; exact CWE.EncryptionStrength.sufficient h

theorem case_326_calculated_only : (
open CWE in ∀ {O A D S L : Type} {m : EncryptionStrength O A D S L} {o}, (∀ a, ¬ m.stored o a ∧ ¬ m.transmitted o a) → ¬ InadequateEncryptionStrength m o
) :=
by intro O A D S L m o h; exact CWE.EncryptionStrength.no_disposition h

theorem case_326_unsound_encryption : (
open CWE in ∀ {O A D S L : Type} {m : EncryptionStrength O A D S L} {o}, (∀ a d s, m.encrypted o a d s → ¬ m.sound s) → ¬ InadequateEncryptionStrength m o
) :=
by intro O A D S L m o h; exact CWE.EncryptionStrength.unsound_only h

end VulnologyTests.Proofs.EncryptionStrength
