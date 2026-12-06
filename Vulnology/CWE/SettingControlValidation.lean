import Vulnology.CWE.ExternallyControlledSetting
import Vulnology.CWE.InputValidationProperties

namespace CWE.SettingControl

/-- An independently required check accepted the input that selected the
disallowed effective configuration value at this same occurrence. -/
theorem accepted_disallowed_value (m : SettingControl S A C V) (s : S) (u : A) (a b : C)
    (v : InputValidation C) (allowed : V → Prop)
    (control : m.ControlAt s u a b) (applies : v.Applies b) (accepted : v.site.check b = some true)
    (property : ∀ x, m.applied s b = some x → v.property b → allowed x)
    (excluded : ∀ x, m.applied s b = some x → ¬ allowed x) :
    ExternalControlOfSystemOrConfigurationSetting m s ∧ ImproperInputValidation v b := by
  obtain ⟨_, y, _, hy, _⟩ := control.2.2.2.2.2
  exact ⟨⟨u, a, b, control⟩, applies,
    fun correct => excluded y hy (property y hy (Decision.accepted_implies_property correct accepted))⟩

/-- Both choices are valid under the complete input contract; a distinct
configuration authority requirement still prevents the user from belonging
to the intended control boundary. -/
theorem valid_choices_can_control :
    ∃ (m : SettingControl Unit Unit Bool Bool) (v : InputValidation Bool),
      m.ControlAt () () false true ∧ ExternalControlOfSystemOrConfigurationSetting m () ∧
      ∀ b, ¬ ImproperInputValidation v b := by
  let m : SettingControl Unit Unit Bool Bool := ⟨fun _ => True, fun _ => True, fun _ _ => False,
    fun _ _ _ => True, fun _ b => some b⟩
  let v : InputValidation Bool := ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => some true⟩, fun _ => True⟩
  have control : m.ControlAt () () false true :=
    ⟨trivial, trivial, id, trivial, trivial, false, true, rfl, rfl, by decide⟩
  exact ⟨m, v, control, ⟨(), false, true, control⟩, fun _ =>
    correctValidation_excludes_improperInputValidation ⟨true, rfl, by simp [v, Decision.Agrees]⟩⟩

end CWE.SettingControl
