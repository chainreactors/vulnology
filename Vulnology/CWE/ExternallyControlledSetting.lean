import Vulnology.CWE.EffectiveChoice

namespace CWE

/-- Each setting identifies one configuration element in a fixed product
context. Choices vary the selected external input while other inputs and
program state remain fixed. An absent result records no effective assignment. -/
structure SettingControl (Setting Actor Choice Value : Type) where
  configuration : Setting → Prop
  user : Actor → Prop
  withinBoundary : Actor → Setting → Prop
  canSupply : Actor → Setting → Choice → Prop
  applied : Setting → Choice → Option Value

def SettingControl.Changes (m : SettingControl S A C V) (s : S) (u : A) (a b : C) : Prop :=
  EffectiveChoice.Changes (m.canSupply u s) (m.applied s) a b

def SettingControl.ControlAt (m : SettingControl S A C V) (s : S) (u : A) (a b : C) : Prop :=
  m.configuration s ∧ m.user u ∧ ¬ m.withinBoundary u s ∧ m.Changes s u a b

def ExternalControlOfSystemOrConfigurationSetting (m : SettingControl S A C V) (s : S) : Prop :=
  ∃ u a b, m.ControlAt s u a b

theorem SettingControl.constant_excludes_control (m : SettingControl S A C V) (s : S) (v : V)
    (constant : ∀ choice actual, m.applied s choice = some actual → actual = v) :
    ¬ ExternalControlOfSystemOrConfigurationSetting m s := by
  rintro ⟨_, a, b, _, _, _, _, _, x, y, hx, hy, distinct⟩
  exact distinct ((constant a x hx).trans (constant b y hy).symm)

end CWE
