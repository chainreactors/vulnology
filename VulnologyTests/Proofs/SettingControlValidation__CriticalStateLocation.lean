import Vulnology.CWE.SettingControlValidation
import Vulnology.CWE.CriticalStateLocation

namespace VulnologyTests.Proofs.SettingControlValidation__CriticalStateLocation

theorem case_15_noncritical_effective_setting_has_no_642 : (
open CWE in ∃ m : SettingControl Unit Unit Bool Bool,
  let state : StoredState Unit Bool Unit Unit Unit :=
    ⟨fun _ v _ => ∃ c, m.applied () c = some v, fun _ _ => False,
     fun _ _ _ _ => True, fun _ _ _ _ => some false⟩
  ExternalControlOfSystemOrConfigurationSetting m () ∧ ¬ ExternalControlOfCriticalStateData state ()
) :=
open CWE in by
  obtain ⟨m, _, _, changed, _⟩ := SettingControl.valid_choices_can_control
  exact ⟨m, changed, fun ⟨_, _, _, _, _, impossible, _⟩ => impossible⟩

end VulnologyTests.Proofs.SettingControlValidation__CriticalStateLocation
