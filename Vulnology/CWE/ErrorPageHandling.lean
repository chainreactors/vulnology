import Vulnology.CWE.ErrorHandlingPolicyModel
import Vulnology.Mod.ExceptionalHandling

namespace CWE.ErrorPageBehavior

def handling (m : ErrorPageBehavior Call Result Page Actor) (unusual : Call → Result → Prop)
    (permitted : Call → Result → Option (Page × Actor) → Prop) :
    ExceptionalConditionHandling Call Result (Page × Actor) where
  inScope := m.inScope
  reached call := ∃ result, m.encounteredError call result
  unusual := unusual
  holds := m.encounteredError
  responded call result response := ∃ page actor, response = some (page, actor) ∧ m.returned call result page actor
  intended := permitted

theorem missingCustomPage_implies_exceptionalHandlingFailure {m : ErrorPageBehavior Call Result Page Actor}
    {unusual : Call → Result → Prop} {permitted : Call → Result → Option (Page × Actor) → Prop} {call}
    (bad : MissingCustomErrorPage m call)
    (classify : ∀ result, m.encounteredError call result → unusual call result)
    (requiresCustom : ∀ result page actor, m.encounteredError call result → m.returned call result page actor →
      permitted call result (some (page, actor)) → m.customized page = some true) :
    ImproperExceptionalConditionHandling (m.handling unusual permitted) call := by
  obtain ⟨scope, result, page, actor, encountered, returned, plain⟩ := bad
  refine ⟨scope, ⟨result, encountered⟩, result, some (page, actor), classify result encountered,
    encountered, ⟨page, actor, rfl, returned⟩, ?_⟩
  intro allowed
  have custom := requiresCustom result page actor encountered returned allowed
  rw [plain] at custom
  contradiction

end CWE.ErrorPageBehavior
