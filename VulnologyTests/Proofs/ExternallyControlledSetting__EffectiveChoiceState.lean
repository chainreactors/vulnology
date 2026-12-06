import Vulnology.CWE.ExternallyControlledSetting
import Vulnology.CWE.EffectiveChoiceState

namespace VulnologyTests.Proofs.ExternallyControlledSetting__EffectiveChoiceState

theorem case_15_to_642_effective_setting_persisted_at_a_denied_location : (
open CWE in ∀ {S A C V L B : Type} (settings : SettingControl S A C V) (state : StoredState S V L A B)
    (site : S) (slot : C → L) (op : B),
  (∀ c v, settings.applied site c = some v → state.stored site v (slot c) ∧ state.critical site v) →
  (∀ actor x y old value, settings.canSupply actor site x → settings.canSupply actor site y →
    settings.applied site x = some old → settings.applied site y = some value → old ≠ value →
    state.accessible site (slot y) actor op) →
  (∀ actor c, settings.user actor → ¬ settings.withinBoundary actor site → settings.canSupply actor site c →
    state.permitted site (slot c) actor op = some false) →
  ExternalControlOfSystemOrConfigurationSetting settings site → ExternalControlOfCriticalStateData state site
) :=
by
  intro S A C V L B settings state site slot op observed accessible denied
  rintro ⟨actor, x, y, _, user, outside, change⟩
  exact state.from_changed_value site slot op change
    (fun v current => (observed y v current).1) (fun v current => (observed y v current).2)
    (fun old value => accessible actor x y old value change.1 change.2.1)
    (denied actor y user outside change.2.1)

end VulnologyTests.Proofs.ExternallyControlledSetting__EffectiveChoiceState
