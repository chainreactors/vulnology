import Vulnology.CWE.FileOperandControl
import Vulnology.CWE.InputValidationProperties

namespace CWE.FileOperandControl

/-- CWE-20 requires an independent required input check for the same choice.
The filesystem path selected by that accepted input violates its required property. -/
theorem invalid_accepted_path (m : FileOperandControl A C R) (u : A) (a b : C)
    (v : InputValidation C) (allowed : String → Prop) (control : m.ControlAt u a b)
    (applies : v.Applies b) (accepted : v.site.check b = some true)
    (policy : ∀ p, m.operand b = some p → v.property b → allowed p)
    (excluded : ∀ p, m.operand b = some p → ¬ allowed p) :
    ExternalControlOfFileNameOrPath m ∧ ImproperInputValidation v b := by
  obtain ⟨_, p, _, hp, _⟩ := control.2.2.2
  exact ⟨⟨u, a, b, control⟩, applies, fun good => excluded p hp (policy p hp (Decision.accepted_implies_property good accepted))⟩

/-- Two valid file names may designate distinct ordinary files. The
independent input-validation contract can be satisfied for both requests. -/
theorem ordinary_valid_paths :
    ∃ (m : FileOperandControl Unit Bool Bool) (v : InputValidation Bool),
      m.ControlAt () false true ∧ ExternalControlOfFileNameOrPath m ∧ ∀ c, ¬ ImproperInputValidation v c := by
  let path (c : Bool) := if c then "beta.txt" else "alpha.txt"
  let resolves (c : Bool) (p : String) (r : Bool) := p = path c ∧ r = c
  let m : FileOperandControl Unit Bool Bool := {
    reference := ⟨fun _ => True, fun c p => p = path c, resolves, fun _ _ => True, resolves⟩
    user := fun _ => True, canSupply := fun _ _ => True, operand := fun c => some (path c)
    used := by intro c p h; cases h; exact ⟨trivial, c, rfl, rfl⟩ }
  let v : InputValidation Bool := ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => some true⟩, fun _ => True⟩
  have control : m.ControlAt () false true := ⟨trivial, trivial, trivial, _, _, rfl, rfl, by decide⟩
  exact ⟨m, v, control, ⟨(), false, true, control⟩, fun _ =>
    correctValidation_excludes_improperInputValidation ⟨true, rfl, by simp [v, Decision.Agrees]⟩⟩

end CWE.FileOperandControl
