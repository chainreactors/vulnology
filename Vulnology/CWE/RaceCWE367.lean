import Vulnology.Theories.TransitionSystem

namespace CWE

/-- A ticket denotes the actual conclusion of a check of a logical resource
designation. The designation may resolve to a different physical object later.
The use relation must bind that same conclusion and designation. -/
structure CheckedResourceUse (Machine Event Resource Ticket : Type) where
  step : Machine → Event → Machine → Prop
  inScope : Resource → Prop
  checks : Machine → Event → Machine → Resource → Ticket → Prop
  conclusionHolds : Machine → Resource → Ticket → Prop
  reliesOn : Machine → Event → Machine → Resource → Ticket → Prop

/-- CWE-367: a real successful check precedes use of the same logical
designation and same conclusion; an admitted intervening execution invalidates
that conclusion. This is neither a raw read nor a physical-object identity test. -/
def TimeOfCheckUseRace {Machine Event Resource Ticket : Type}
    (p : CheckedResourceUse Machine Event Resource Ticket) (initial : Machine) : Prop :=
  ∃ events before check checked between beforeUse use after resource ticket,
    TransitionSystem.Runs p.step initial events before ∧ p.step before check checked ∧
    p.inScope resource ∧ p.checks before check checked resource ticket ∧
    p.conclusionHolds checked resource ticket ∧
    TransitionSystem.Runs p.step checked between beforeUse ∧
    ¬ p.conclusionHolds beforeUse resource ticket ∧
    p.step beforeUse use after ∧ p.reliesOn beforeUse use after resource ticket

theorem check_stability_excludes_timeOfCheckUseRace {Machine Event Resource Ticket : Type}
    {p : CheckedResourceUse Machine Event Resource Ticket} {initial : Machine}
    (stable : ∀ events before check checked between beforeUse use after resource ticket,
      TransitionSystem.Runs p.step initial events before → p.step before check checked →
      p.inScope resource → p.checks before check checked resource ticket →
      p.conclusionHolds checked resource ticket →
      TransitionSystem.Runs p.step checked between beforeUse →
      p.step beforeUse use after → p.reliesOn beforeUse use after resource ticket →
      p.conclusionHolds beforeUse resource ticket) : ¬ TimeOfCheckUseRace p initial := by
  rintro ⟨events, before, check, checked, between, beforeUse, use, after, resource, ticket,
    run, checkedStep, scope, conclusion, held, interference, invalid, useStep, relied⟩
  exact invalid (stable events before check checked between beforeUse use after resource ticket
    run checkedStep scope conclusion held interference useStep relied)

end CWE
