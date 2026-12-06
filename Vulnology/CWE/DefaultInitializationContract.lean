import Vulnology.CWE.InsecureDefaultInitialization
import Vulnology.CWE.InitializationAttemptModel
import Vulnology.CWE.ResourceInitializationModel

namespace CWE.DefaultSettingPolicy

theorem incorrect_attempt (p : DefaultSettingPolicy R O V) (e : AppliedSetting R O V)
    (m : InitializationAttempt R T X) (x : X) (t : T)
    (scope : m.initialization.history.inScope e.resource t) (attempt : m.attempts x e.resource t)
    (contract : ¬ p.secure e.resource e.value → m.violatesContract x)
    (bad : InitializationOfResourceWithInsecureDefault p e) : IncorrectResourceInitialization m x :=
  ⟨contract bad.2.2, e.resource, t, scope, attempt⟩

theorem improper_resource (p : DefaultSettingPolicy R O V) (e : AppliedSetting R O V)
    (m : ResourceInitialization R T) (t : T)
    (scope : m.history.inScope e.resource t) (due : m.due e.resource t)
    (contract : ¬ p.secure e.resource e.value → m.violatesContract e.resource t)
    (bad : InitializationOfResourceWithInsecureDefault p e) : ImproperInitialization m e.resource t :=
  ⟨scope, due, contract bad.2.2⟩

abbrev laterSetting : AppliedSetting Unit Unit Nat := ⟨.set, (), (), 0⟩
abbrev changeAtInstall : DefaultSettingPolicy Unit Unit Nat :=
  ⟨fun _ _ value => value = 0, fun _ _ _ role => role = .installer, fun _ value => 0 < value⟩

theorem later_default : InitializationOfResourceWithInsecureDefault changeAtInstall laterSetting :=
  ⟨rfl, ⟨.installer, rfl⟩, by decide⟩

theorem outside_attempt (m : InitializationAttempt Unit T X) (x : X) (absent : ∀ r t, ¬ m.attempts x r t) :
    InitializationOfResourceWithInsecureDefault changeAtInstall laterSetting ∧ ¬ IncorrectResourceInitialization m x := by
  refine ⟨later_default, ?_⟩
  rintro ⟨_, r, t, _, ran⟩
  exact absent r t ran

theorem before_due (m : ResourceInitialization Unit T) (t : T) (later : ¬ m.due () t) :
    InitializationOfResourceWithInsecureDefault changeAtInstall laterSetting ∧ ¬ ImproperInitialization m () t :=
  ⟨later_default, fun bad => later bad.2.1⟩

end CWE.DefaultSettingPolicy
