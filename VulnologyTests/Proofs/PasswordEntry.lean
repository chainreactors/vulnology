import Vulnology.CWE.PasswordEntry

namespace VulnologyTests.Proofs.PasswordEntry

theorem case_549_echo : (
open CWE in ∀ {I C : Type} (e : PasswordEntry I C), e.unmasked = true ↔ MissingPasswordFieldMasking e
) :=
@CWE.PasswordEntry.visible_iff

theorem case_549_boundaries : (
open CWE in ∀ {I C : Type} (i : I) (c : C), MissingPasswordFieldMasking ⟨i, c, true, some .literal⟩ ∧ ¬ MissingPasswordFieldMasking ⟨i, c, false, some .literal⟩ ∧ ¬ MissingPasswordFieldMasking ⟨i, c, true, some .substituted⟩ ∧ ¬ MissingPasswordFieldMasking ⟨i, c, true, some .suppressed⟩ ∧ ¬ MissingPasswordFieldMasking ⟨i, c, true, none⟩
) :=
@CWE.PasswordEntry.boundaries

end VulnologyTests.Proofs.PasswordEntry
