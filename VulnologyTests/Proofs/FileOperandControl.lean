import Vulnology.CWE.FileOperandControl

namespace VulnologyTests.Proofs.FileOperandControl

theorem case_73_different_used_operands : (
∀ {A C R : Type} (m : CWE.FileOperandControl A C R) (u : A) (a b : C), m.ControlAt u a b → ∃ p q x y, p ≠ q ∧ m.reference.uses a p x ∧ m.reference.uses b q y
) :=
@CWE.FileOperandControl.different_used_paths

theorem case_73_no_filesystem_use : (
∀ {A C R : Type} (m : CWE.FileOperandControl A C R), (∀ (c : C) (p : String) (r : R), ¬ m.reference.uses c p r) → ¬ CWE.ExternalControlOfFileNameOrPath m
) :=
@CWE.FileOperandControl.selection_without_use

end VulnologyTests.Proofs.FileOperandControl
