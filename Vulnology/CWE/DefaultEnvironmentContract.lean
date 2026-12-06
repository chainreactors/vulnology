import Vulnology.CWE.InsecureDefaultInitialization
import Vulnology.CWE.CWE344InvariantEnvironmentValue

namespace CWE.DefaultSettingPolicy

/-- The default is also invariant when every admitted selection yields its
value and distinct environments permit or require variation at this use. -/
theorem invariant_default (p : DefaultSettingPolicy R O V) (e : AppliedSetting R O V)
    (m : EnvironmentValueUse E V) (first second : E)
    (selectedDefault : p.designated e.resource e.origin e.value → ∀ env v, m.selected env v → v = e.value)
    (firstUsed : m.selected first e.value) (secondUsed : m.selected second e.value)
    (distinct : first ≠ second) (varies : m.mayVary first second ∨ m.shouldVary first second)
    (bad : InitializationOfResourceWithInsecureDefault p e) : UseOfInvariantValueInDynamicallyChangingContext m :=
  ⟨e.value, selectedDefault bad.1, first, second, distinct, firstUsed, secondUsed, varies⟩

theorem different_defaults :
    ∃ (p : DefaultSettingPolicy Bool Unit Bool) (e : AppliedSetting Bool Unit Bool) (m : EnvironmentValueUse Bool Bool),
      InitializationOfResourceWithInsecureDefault p e ∧ m.selected false e.value ∧
      p.designated true () true ∧ m.selected true true ∧ ¬ UseOfInvariantValueInDynamicallyChangingContext m := by
  let p : DefaultSettingPolicy Bool Unit Bool :=
    ⟨fun r _ v => v = r, fun _ _ _ role => role = .maintainer, fun _ _ => False⟩
  let e : AppliedSetting Bool Unit Bool := ⟨.initialize, false, (), false⟩
  let m : EnvironmentValueUse Bool Bool := ⟨(· = ·), fun _ _ => True, fun _ _ => False⟩
  exact ⟨p, e, m, ⟨rfl, ⟨.maintainer, rfl⟩, id⟩, rfl, rfl, rfl,
    m.different_values_exclude_invariance (a := false) (x := false) rfl (b := true) (y := true) rfl (by decide)⟩

end CWE.DefaultSettingPolicy
