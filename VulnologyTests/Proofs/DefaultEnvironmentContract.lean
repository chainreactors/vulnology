import Vulnology.CWE.DefaultEnvironmentContract

namespace VulnologyTests.Proofs.DefaultEnvironmentContract

theorem case_1188_invariant_default : (
∀ {R O V E : Type} (p : CWE.DefaultSettingPolicy R O V) (e : CWE.AppliedSetting R O V) (m : CWE.EnvironmentValueUse E V) (first second : E), (p.designated e.resource e.origin e.value → ∀ (env : E) (v : V), m.selected env v → v = e.value) → m.selected first e.value → m.selected second e.value → first ≠ second → m.mayVary first second ∨ m.shouldVary first second → CWE.InitializationOfResourceWithInsecureDefault p e → CWE.UseOfInvariantValueInDynamicallyChangingContext m
) :=
@CWE.DefaultSettingPolicy.invariant_default

theorem case_1188_varying_defaults : (
∃ (p : CWE.DefaultSettingPolicy Bool Unit Bool) (e : CWE.AppliedSetting Bool Unit Bool) (m : CWE.EnvironmentValueUse Bool Bool), CWE.InitializationOfResourceWithInsecureDefault p e ∧ m.selected false e.value ∧ p.designated true () true ∧ m.selected true true ∧ ¬ CWE.UseOfInvariantValueInDynamicallyChangingContext m
) :=
@CWE.DefaultSettingPolicy.different_defaults

end VulnologyTests.Proofs.DefaultEnvironmentContract
