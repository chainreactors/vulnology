/-! A strict partial order for actual event occurrences. Incomparable events
need not be ordered; log position alone does not establish causal precedence. -/
namespace EventOrder

universe u

structure Strict (Moment : Type u) where
  before : Moment → Moment → Prop
  irreflexive : ∀ moment, ¬ before moment moment
  transitive : ∀ {a b c}, before a b → before b c → before a c

theorem Strict.not_reverse (order : Strict Moment) {a b : Moment}
    (forward : order.before a b) : ¬ order.before b a := by
  intro backward
  exact order.irreflexive a (order.transitive forward backward)

end EventOrder
