import Vulnology.CWE.SettingReference

namespace VulnologyTests.Proofs.SettingReference

theorem case_15_selected_resource_to_610 : (
open CWE in ∃ (m : SettingControl Unit Unit Bool Bool) (r : ReferenceResolution Bool Bool Bool), ExternalControlOfSystemOrConfigurationSetting m () ∧ ExternallyControlledReferenceToAnotherSphere (m.reference () r) true ∧ ¬ ExternallyControlledReferenceToAnotherSphere (m.reference () r) false
) :=
CWE.SettingControl.selected_name_crosses

theorem case_15_local_effective_value_without_reference : (
open CWE in ∃ (m : SettingControl Unit Unit Bool Bool) (r : ReferenceResolution Bool Bool Unit), ExternalControlOfSystemOrConfigurationSetting m () ∧ ∀ c, ¬ ExternallyControlledReferenceToAnotherSphere (m.reference () r) c
) :=
CWE.SettingControl.local_value_boundary

end VulnologyTests.Proofs.SettingReference
