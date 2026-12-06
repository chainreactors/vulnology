import Vulnology.CWE.DefaultInitializationContract

namespace VulnologyTests.Proofs.DefaultInitializationContract

theorem case_1188_attempt_contract : (
∀ {R O V : Type} {T : Type} {X : Type} (p : CWE.DefaultSettingPolicy R O V) (e : CWE.AppliedSetting R O V) (m : CWE.InitializationAttempt R T X) (x : X) (t : T), m.initialization.history.inScope e.resource t → m.attempts x e.resource t → (¬ p.secure e.resource e.value → m.violatesContract x) → CWE.InitializationOfResourceWithInsecureDefault p e → CWE.IncorrectResourceInitialization m x
) :=
@CWE.DefaultSettingPolicy.incorrect_attempt

theorem case_1188_later_setting : (
∀ {T : Type} {X : Type} (m : CWE.InitializationAttempt Unit T X) (x : X), (∀ (r : Unit) (t : T), ¬ m.attempts x r t) → CWE.InitializationOfResourceWithInsecureDefault CWE.DefaultSettingPolicy.changeAtInstall CWE.DefaultSettingPolicy.laterSetting ∧ ¬ CWE.IncorrectResourceInitialization m x
) :=
@CWE.DefaultSettingPolicy.outside_attempt

theorem case_1188_due_resource_contract : (
∀ {R O V : Type} {T : Type} (p : CWE.DefaultSettingPolicy R O V) (e : CWE.AppliedSetting R O V) (m : CWE.ResourceInitialization R T) (t : T), m.history.inScope e.resource t → m.due e.resource t → (¬ p.secure e.resource e.value → m.violatesContract e.resource t) → CWE.InitializationOfResourceWithInsecureDefault p e → CWE.ImproperInitialization m e.resource t
) :=
@CWE.DefaultSettingPolicy.improper_resource

theorem case_1188_before_deadline : (
∀ {T : Type} (m : CWE.ResourceInitialization Unit T) (t : T), ¬ m.due () t → CWE.InitializationOfResourceWithInsecureDefault CWE.DefaultSettingPolicy.changeAtInstall CWE.DefaultSettingPolicy.laterSetting ∧ ¬ CWE.ImproperInitialization m () t
) :=
@CWE.DefaultSettingPolicy.before_due

end VulnologyTests.Proofs.DefaultInitializationContract
