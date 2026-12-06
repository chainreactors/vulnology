import Vulnology.CWE.ReturnValueExamples
import Vulnology.Mod.ExceptionalCheck

/-! Return-value checks are one source of exceptional-condition decisions.
Taxonomy is not a proof: promotion requires that the same return condition is
approved as unusual. Other checks, including asynchronous state, need no return. -/
namespace CWE

def ReturnValueCheck.exceptionalChecks
    (m : ReturnValueCheck Call Value) (unusual : Call → Value → Prop) :
    ExceptionalConditionCheck (Call × Value) Unit where
  inScope := fun site => m.inScope site.1
  reached := fun site => m.returned site.1 = some site.2
  unusual := fun site _ => unusual site.1 site.2
  required := fun site _ => m.requiresCheck site.1 site.2
  holds := fun site _ => m.exceptional site.1 site.2
  check := fun site _ => m.check site.1 site.2

theorem uncheckedReturn_implies_exceptionalCheckFailure
    {m : ReturnValueCheck Call Value} {unusual : Call → Value → Prop} {call}
    (h : UncheckedReturnValue m call)
    (rare : ∀ value, m.returned call = some value → unusual call value) :
    ∃ value, ImproperExceptionalConditionCheck (m.exceptionalChecks unusual) (call, value) := by
  rcases h with ⟨scope, value, returned, required, absent⟩
  refine ⟨value, scope, returned, (), rare value returned, required, ?_⟩
  change ¬ Decision.Correct (m.exceptional call value) (m.check call value)
  rw [absent]
  exact Decision.absent_not_correct _

theorem incorrectReturnCheck_implies_exceptionalCheckFailure
    {m : ReturnValueCheck Call Value} {unusual : Call → Value → Prop} {call}
    (h : IncorrectReturnValueCheck m call)
    (rare : ∀ value, m.returned call = some value → unusual call value) :
    ∃ value, ImproperExceptionalConditionCheck (m.exceptionalChecks unusual) (call, value) := by
  rcases h with ⟨scope, value, returned, required, exceptional, performed⟩
  refine ⟨value, scope, returned, (), rare value returned, required, ?_⟩
  change ¬ Decision.Correct (m.exceptional call value) (m.check call value)
  intro correct
  exact Decision.rejected_implies_not_property correct performed exceptional

theorem unexpectedReturn_implies_exceptionalCheckFailure
    {m : UnexpectedReturn Call Value} {unusual : Call → Value → Prop} {call}
    (unexpected : UnexpectedReturnValue m call)
    (classify : ∀ value, m.returns.returned call = some value → m.legitimate call value →
      ¬ m.expected call value → unusual call value ∧ m.returns.exceptional call value) :
    ∃ value, ImproperExceptionalConditionCheck (m.returns.exceptionalChecks unusual) (call, value) := by
  obtain ⟨scope, value, returned, required, legitimate, unanticipated, missed⟩ := unexpected
  obtain ⟨rare, exceptional⟩ := classify value returned legitimate unanticipated
  refine ⟨value, scope, returned, (), rare, required, ?_⟩
  rintro ⟨decision, performed, agreement⟩
  exact missed (performed.trans (congrArg some (agreement.mpr exceptional)))

end CWE
