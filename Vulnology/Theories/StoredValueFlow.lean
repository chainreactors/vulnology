import Vulnology.Theories.TransitionSystem

namespace CWE

/-- Source assignments and subsequent uses of the value they store. Reads at
one state precede its replacement writes. Scope exit has no successor or use.
The model does not require an assignment site to be reachable from program
entry; feasibility and the absence of subsequent uses are separate properties. -/
structure StoredValueFlow (State Event Assignment Binding : Type) where
  assigned : Assignment → Binding → Prop
  afterAssignment : Assignment → State → Prop
  step : State → Event → State → Prop
  reads : State → Binding → Prop
  writes : State → Binding → Prop

namespace StoredValueFlow

variable {State Event Assignment Binding : Type}

def preservesValue (m : StoredValueFlow State Event Assignment Binding) (binding : Binding)
    (before : State) (event : Event) (after : State) : Prop :=
  m.step before event after ∧ ¬ m.writes before binding

def valueUsed (m : StoredValueFlow State Event Assignment Binding) (assignment : Assignment) (binding : Binding) : Prop :=
  ∃ start state trace, m.afterAssignment assignment start ∧
    TransitionSystem.Runs (m.preservesValue binding) start trace state ∧ m.reads state binding

end StoredValueFlow

theorem StoredValueFlow.invariant_excludes_use {State Event Assignment Binding : Type}
    {m : StoredValueFlow State Event Assignment Binding} {assignment : Assignment} {binding : Binding}
    {region : State → Prop}
    (starts : ∀ state, m.afterAssignment assignment state → region state)
    (closed : ∀ before event after, m.step before event after → region before →
      ¬ m.writes before binding → region after)
    (unread : ∀ state, region state → ¬ m.reads state binding) :
    ¬ m.valueUsed assignment binding := by
  rintro ⟨start, state, trace, initial, run, read⟩
  have reached := TransitionSystem.invariant (fun before event after edge member =>
    closed before event after edge.1 member edge.2) (starts start initial) run
  exact unread state reached read


end CWE
