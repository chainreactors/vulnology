import Vulnology.CWE.EffectiveChoice
import Vulnology.CWE.CriticalStateLocation

namespace CWE.StoredState

theorem from_changed_value {O C V L A B : Type}
    (state : StoredState O V L A B) (occurrence : O) (location : C → L) (operation : B)
    {canSupply : C → Prop} {effective : C → Option V} {actor : A} {first second : C}
    (changed : EffectiveChoice.Changes canSupply effective first second)
    (stored : ∀ value, effective second = some value → state.stored occurrence value (location second))
    (critical : ∀ value, effective second = some value → state.critical occurrence value)
    (access : ∀ old value, effective first = some old → effective second = some value → old ≠ value →
      state.accessible occurrence (location second) actor operation)
    (denied : state.permitted occurrence (location second) actor operation = some false) :
    ExternalControlOfCriticalStateData state occurrence := by
  obtain ⟨_, _, old, value, prior, current, different⟩ := changed
  exact ⟨value, location second, actor, operation, stored value current, critical value current,
    access old value prior current different, denied⟩

end CWE.StoredState
