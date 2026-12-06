import Vulnology.CWE.VariableDefault

namespace VulnologyTests.Proofs.VariableDefault

theorem case_453_threshold : (
open CWE CWE.VariableDefaults in ∀ {R O V : Type} (m : VariableDefaults R O V) (e : AppliedSetting R O V), e.operation = .initialize → m.internal e.resource → m.designated e.resource e.origin e.value → ¬ m.secure e.resource e.value → InsecureDefaultVariableInitialization m e
) :=
fun _ _ initial internal designated insecure => ⟨initial, internal, designated, Or.inl insecure⟩

theorem case_453_stronger_possible : (
open CWE CWE.VariableDefaults in ∀ {R O V : Type} (m : VariableDefaults R O V) (e : AppliedSetting R O V), e.operation = .initialize → m.internal e.resource → m.designated e.resource e.origin e.value → m.secure e.resource e.value → (InsecureDefaultVariableInitialization m e ↔ m.strongerAvailable e.resource e.value)
) :=
CWE.VariableDefaults.secure_default_iff

theorem case_453_override : (
open CWE CWE.VariableDefaults in ∀ {R O V : Type} (m : VariableDefaults R O V) (e : AppliedSetting R O V), ¬ m.designated e.resource e.origin e.value → ¬ InsecureDefaultVariableInitialization m e
) :=
CWE.VariableDefaults.override

theorem case_453_later_assignment : (
open CWE CWE.VariableDefaults in ∀ {R O V : Type} (m : VariableDefaults R O V) (e : AppliedSetting R O V), e.operation = .set → ¬ InsecureDefaultVariableInitialization m e
) :=
CWE.VariableDefaults.later_assignment

theorem case_453_external : (
open CWE CWE.VariableDefaults in ∀ {R O V : Type} (m : VariableDefaults R O V) (e : AppliedSetting R O V), ¬ m.internal e.resource → ¬ InsecureDefaultVariableInitialization m e
) :=
fun _ _ external bad => external bad.2.1

end VulnologyTests.Proofs.VariableDefault
