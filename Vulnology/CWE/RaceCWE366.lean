import Vulnology.Theories.TransitionSystem

namespace CWE

structure ThreadResourceUse (Machine Event Resource Thread : Type) where
  step : Machine → Event → Machine → Prop
  inScope : Resource → Prop
  isThread : Thread → Prop
  simultaneous : Machine → Resource → Thread → Thread → Prop
  uses : Machine → Event → Machine → Resource → Thread → Prop
  validUse : Machine → Event → Resource → Thread → Prop

/-- CWE-366: two actual threads simultaneously use one resource and admit an
invalid use under its approved execution semantics. The possible witness need
not be the currently observed run; no observed crash or corruption is needed. -/
def ThreadExecutionRace {Machine Event Resource Thread : Type}
    (p : ThreadResourceUse Machine Event Resource Thread) (initial : Machine) : Prop :=
  ∃ events before event after resource first second,
    TransitionSystem.Runs p.step initial events before ∧ p.step before event after ∧
    p.inScope resource ∧ p.isThread first ∧ p.isThread second ∧ first ≠ second ∧
    p.simultaneous before resource first second ∧
    p.uses before event after resource first ∧ ¬ p.validUse before event resource first

theorem all_uses_valid_excludes_threadRace {Machine Event Resource Thread : Type}
    {p : ThreadResourceUse Machine Event Resource Thread} {initial : Machine}
    (valid : ∀ events before event after resource first second,
      TransitionSystem.Runs p.step initial events before → p.step before event after →
      p.inScope resource → p.isThread first → p.isThread second → first ≠ second →
      p.simultaneous before resource first second → p.uses before event after resource first →
      p.validUse before event resource first) : ¬ ThreadExecutionRace p initial := by
  rintro ⟨events, before, event, after, resource, first, second,
    run, move, scope, one, two, different, simultaneous, use, invalid⟩
  exact invalid (valid events before event after resource first second run move scope one two different simultaneous use)

end CWE
