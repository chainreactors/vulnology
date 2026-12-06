import Vulnology.CWE.SettingControlValidation

namespace VulnologyTests.Proofs.SettingControlValidation

theorem case_15_accepted_setting_invalid : (
∀ {S A C V : Type} (m : CWE.SettingControl S A C V) (s : S) (u : A) (a b : C) (v : CWE.InputValidation C) (allowed : V → Prop), m.ControlAt s u a b → v.Applies b → v.site.check b = some true → (∀ (x : V), m.applied s b = some x → v.property b → allowed x) → (∀ (x : V), m.applied s b = some x → ¬ allowed x) → CWE.ExternalControlOfSystemOrConfigurationSetting m s ∧ CWE.ImproperInputValidation v b
) :=
@CWE.SettingControl.accepted_disallowed_value

theorem case_15_validated_settings_still_controlled : (
∃ (m : CWE.SettingControl Unit Unit Bool Bool) (v : CWE.InputValidation Bool), m.ControlAt () () false true ∧ CWE.ExternalControlOfSystemOrConfigurationSetting m () ∧ ∀ (b : Bool), ¬ CWE.ImproperInputValidation v b
) :=
@CWE.SettingControl.valid_choices_can_control

end VulnologyTests.Proofs.SettingControlValidation
