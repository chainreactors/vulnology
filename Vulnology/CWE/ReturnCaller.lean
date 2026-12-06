import Vulnology.Mod.ReturnValueCheck
import Vulnology.Mod.CallerSpecification

namespace CWE.ReturnValueCheck

def callerContract (m : ReturnValueCheck Call Value)
    (required : Call → Value → CallerSpecification.Origin → Prop) :
    CallerSpecification.Model Call Value Unit Bool Unit where
  behavior _ := {
    inScope := m.inScope
    specified call value _ := m.requiresCheck call value
    performs call value _ decision := m.returned call = some value ∧ m.check call value = some decision
    conforms call value _ decision := Decision.Agrees (m.exceptional call value) decision }
  required call value _ authority _ := required call value authority

theorem incorrectReturn_implies_callerViolation {m : ReturnValueCheck Call Value}
    {required : Call → Value → CallerSpecification.Origin → Prop} {call}
    (bad : IncorrectReturnValueCheck m call)
    (obligation : ∀ value, m.returned call = some value → m.requiresCheck call value →
      m.exceptional call value → ∃ authority, required call value authority) :
    ImproperFollowingOfSpecificationByCaller (m.callerContract required) call := by
  obtain ⟨scope, value, returned, needsCheck, exceptional, rejected⟩ := bad
  obtain ⟨authority, applies⟩ := obligation value returned needsCheck exceptional
  exact ⟨authority, (), scope, value, (), false, ⟨needsCheck, applies⟩, ⟨returned, rejected⟩,
    fun agrees => Bool.noConfusion (agrees.mpr exceptional)⟩

end CWE.ReturnValueCheck
