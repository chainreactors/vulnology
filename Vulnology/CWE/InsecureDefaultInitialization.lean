import Vulnology.Theories.Material
import Vulnology.CWE.AppliedSetting

namespace CWE

inductive ReplacementRole where | installer | administrator | maintainer
  deriving DecidableEq, Lean.FromJson

structure DefaultSettingPolicy (Resource Origin Value : Type) where
  designated : Resource → Origin → Value → Prop
  intendedChange : Resource → Origin → Value → ReplacementRole → Prop
  secure : Resource → Value → Prop

/-- An initialization or later setting uses a designated default intended
for replacement by the installer, administrator or maintainer. Security is
evaluated in the installation/configuration of this assignment. -/
def InitializationOfResourceWithInsecureDefault (p : DefaultSettingPolicy R O V) (e : AppliedSetting R O V) : Prop :=
  p.designated e.resource e.origin e.value ∧ (∃ role, p.intendedChange e.resource e.origin e.value role) ∧
    ¬ p.secure e.resource e.value

theorem DefaultSettingPolicy.secure_value (p : DefaultSettingPolicy R O V) (e : AppliedSetting R O V)
    (secure : p.secure e.resource e.value) : ¬ InitializationOfResourceWithInsecureDefault p e :=
  fun bad => bad.2.2 secure

end CWE
