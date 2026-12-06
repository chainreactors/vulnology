import Vulnology.Theories.TransitionSystem

namespace CWE

/-- Execution and source occurrence identities for one approved product scope.
The same statement may occur in many execution states. -/
structure CodeExecution (State Event Site : Type) where
  entry : State → Prop
  step : State → Event → State → Prop
  occurs : Site → Prop
  atSite : State → Site → Prop

def DeadCode {State Event Site : Type} (m : CodeExecution State Event Site) (site : Site) : Prop :=
  m.occurs site ∧ ¬ ∃ entry state trace,
    m.entry entry ∧ TransitionSystem.Runs m.step entry trace state ∧ m.atSite state site

/-- An invariant over-approximates all executions. Excluding each state at a
present statement is enough; observed traces alone cannot certify dead code. -/
theorem invariant_excludes_statement {State Event Site : Type} {m : CodeExecution State Event Site} {site : Site}
    (present : m.occurs site) {safe : State → Prop} (starts : ∀ state, m.entry state → safe state)
    (preserves : ∀ before event after, m.step before event after → safe before → safe after)
    (excludes : ∀ state, safe state → ¬ m.atSite state site) : DeadCode m site := by
  refine ⟨present, ?_⟩
  rintro ⟨entry, state, trace, start, run, atSite⟩
  exact excludes state (TransitionSystem.invariant preserves (starts entry start) run) atSite

end CWE
