import Vulnology.CWE.VariableDefaultReplacement

namespace VulnologyTests.Proofs.VariableDefaultReplacement

theorem case_453_to_1188 : (
open CWE CWE.VariableDefaults in ∀ {R O V : Type} (m : VariableDefaults R O V) (e : AppliedSetting R O V), InsecureDefaultVariableInitialization m e → ∀ change, (InitializationOfResourceWithInsecureDefault (m.replacementPolicy change) e ↔ (∃ role, change e.resource e.origin e.value role) ∧ ¬ m.secure e.resource e.value)
) :=
fun _ _ => CWE.VariableDefaults.parent_iff

theorem case_453_no_replacement : (
open CWE CWE.VariableDefaults in ∀ {R O V : Type} (m : VariableDefaults R O V) (e : AppliedSetting R O V), InsecureDefaultVariableInitialization m e → InsecureDefaultVariableInitialization m e ∧ ¬ InitializationOfResourceWithInsecureDefault (m.replacementPolicy (fun _ _ _ _ => False)) e
) :=
fun _ _ => CWE.VariableDefaults.no_replacement

theorem case_453_secure_but_weaker : (
open CWE CWE.VariableDefaults in let m : VariableDefaults Unit Unit Bool := ⟨fun _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ => True, fun _ a b => b = true → a = true⟩; let e : AppliedSetting Unit Unit Bool := ⟨.initialize, (), (), false⟩; InsecureDefaultVariableInitialization m e ∧ ¬ InitializationOfResourceWithInsecureDefault (m.replacementPolicy (fun _ _ _ r => r = .installer)) e
) :=
CWE.VariableDefaults.secure_but_weaker

end VulnologyTests.Proofs.VariableDefaultReplacement
