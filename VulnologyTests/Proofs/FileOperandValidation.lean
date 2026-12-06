import Vulnology.CWE.FileOperandValidation

namespace VulnologyTests.Proofs.FileOperandValidation

theorem case_73_accepted_invalid_operand : (
∀ {A C R : Type} (m : CWE.FileOperandControl A C R) (u : A) (a b : C) (v : CWE.InputValidation C) (allowed : String → Prop), m.ControlAt u a b → v.Applies b → v.site.check b = some true → (∀ (p : String), m.operand b = some p → v.property b → allowed p) → (∀ (p : String), m.operand b = some p → ¬ allowed p) → CWE.ExternalControlOfFileNameOrPath m ∧ CWE.ImproperInputValidation v b
) :=
@CWE.FileOperandControl.invalid_accepted_path

theorem case_73_two_valid_files : (
∃ (m : CWE.FileOperandControl Unit Bool Bool) (v : CWE.InputValidation Bool), m.ControlAt () false true ∧ CWE.ExternalControlOfFileNameOrPath m ∧ ∀ (c : Bool), ¬ CWE.ImproperInputValidation v c
) :=
@CWE.FileOperandControl.ordinary_valid_paths

end VulnologyTests.Proofs.FileOperandValidation
