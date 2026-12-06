import Vulnology.CWE.VariableDefault
import Vulnology.CWE.InsecureDefaultInitialization

namespace CWE.VariableDefaults

/-- Replacement intent is a separate installation policy. Both definitions
use the same designated origin, actual value, and security threshold. -/
def replacementPolicy (m : VariableDefaults R O V) (change : R → O → V → ReplacementRole → Prop) :
    DefaultSettingPolicy R O V := ⟨m.designated, change, m.secure⟩

theorem parent_iff {m : VariableDefaults R O V} {e : AppliedSetting R O V}
    (bad : InsecureDefaultVariableInitialization m e) (change : R → O → V → ReplacementRole → Prop) :
    InitializationOfResourceWithInsecureDefault (m.replacementPolicy change) e ↔
      (∃ role, change e.resource e.origin e.value role) ∧ ¬ m.secure e.resource e.value :=
  ⟨fun parent => parent.2, fun rest => ⟨bad.2.2.1, rest⟩⟩

theorem no_replacement {m : VariableDefaults R O V} {e : AppliedSetting R O V}
    (bad : InsecureDefaultVariableInitialization m e) :
    InsecureDefaultVariableInitialization m e ∧
      ¬ InitializationOfResourceWithInsecureDefault (m.replacementPolicy (fun _ _ _ _ => False)) e :=
  ⟨bad, fun parent => by obtain ⟨_, impossible⟩ := parent.2.1; exact impossible⟩

/-- Both values meet the security threshold; the other feasible value
provides a strictly stronger guarantee. An installer may replace the value. -/
theorem secure_but_weaker :
    let m : VariableDefaults Unit Unit Bool :=
      ⟨fun _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ => True,
       fun _ a b => b = true → a = true⟩
    let e : AppliedSetting Unit Unit Bool := ⟨.initialize, (), (), false⟩
    InsecureDefaultVariableInitialization m e ∧
      ¬ InitializationOfResourceWithInsecureDefault (m.replacementPolicy (fun _ _ _ r => r = .installer)) e := by
  exact ⟨⟨rfl, trivial, trivial, Or.inr ⟨true, trivial, fun _ => rfl, fun reverse => by cases reverse rfl⟩⟩,
    fun parent => parent.2.2 trivial⟩

end CWE.VariableDefaults
