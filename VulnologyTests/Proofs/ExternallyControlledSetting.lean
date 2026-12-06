import Vulnology.CWE.ExternallyControlledSetting

namespace VulnologyTests.Proofs.ExternallyControlledSetting

theorem case_15_fixed_effective_setting : (
∀ {S A C V : Type} (m : CWE.SettingControl S A C V) (s : S) (v : V), (∀ (choice : C) (actual : V), m.applied s choice = some actual → actual = v) → ¬ CWE.ExternalControlOfSystemOrConfigurationSetting m s
) :=
@CWE.SettingControl.constant_excludes_control

end VulnologyTests.Proofs.ExternallyControlledSetting
