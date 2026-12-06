import Vulnology.CWE.AppliedSetting
import Vulnology.Theories.SecurityComparison

namespace CWE

/-- The resource identifies the variable and its installation context. A
designated default includes its origin, so an override can have the same
value. Feasibility and the security comparison cover that same variable. -/
structure VariableDefaults (Resource Origin Value : Type) where
  internal : Resource → Prop
  designated : Resource → Origin → Value → Prop
  secure : Resource → Value → Prop
  possible : Resource → Value → Prop
  atLeastAsSecure : Resource → Value → Value → Prop

def VariableDefaults.strongerAvailable (m : VariableDefaults R O V) (r : R) (v : V) : Prop :=
  SecurityComparison.StrongerAvailable (m.possible r) (m.atLeastAsSecure r) v

def InsecureDefaultVariableInitialization (m : VariableDefaults R O V) (e : AppliedSetting R O V) : Prop :=
  e.operation = .initialize ∧ m.internal e.resource ∧ m.designated e.resource e.origin e.value ∧
    (¬ m.secure e.resource e.value ∨ m.strongerAvailable e.resource e.value)

namespace VariableDefaults

theorem secure_default_iff (m : VariableDefaults R O V) (e : AppliedSetting R O V)
    (initial : e.operation = .initialize) (internal : m.internal e.resource)
    (defaulted : m.designated e.resource e.origin e.value) (secure : m.secure e.resource e.value) :
    InsecureDefaultVariableInitialization m e ↔ m.strongerAvailable e.resource e.value :=
  ⟨fun bad => bad.2.2.2.resolve_left (fun insecure => insecure secure),
   fun stronger => ⟨initial, internal, defaulted, Or.inr stronger⟩⟩

theorem override (m : VariableDefaults R O V) (e : AppliedSetting R O V)
    (other : ¬ m.designated e.resource e.origin e.value) : ¬ InsecureDefaultVariableInitialization m e :=
  fun bad => other bad.2.2.1

theorem later_assignment (m : VariableDefaults R O V) (e : AppliedSetting R O V)
    (later : e.operation = .set) : ¬ InsecureDefaultVariableInitialization m e :=
  fun bad => by cases later.symm.trans bad.1

end VariableDefaults
end CWE
