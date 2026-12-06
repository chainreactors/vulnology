import Vulnology.Theories.TransitionSystem

namespace TransitionSystem

/-- Finite prefixes, stopped executions and infinite executions are distinct.
Keeping only terminating return values can hide a changed error or divergence. -/
inductive Behavior (State Event : Type) where
  | finite (trace : List Event) (finalState : State)
  | stopped (trace : List Event) (finalState : State)
  | infinite (states : Nat → State) (events : Nat → Event)

def InfiniteRun {State Event : Type} (step : State → Event → State → Prop)
    (states : Nat → State) (events : Nat → Event) : Prop :=
  ∀ n, step (states n) (events n) (states (n + 1))

def Produces {State Event : Type} (step : State → Event → State → Prop)
    (initial : State) : Behavior State Event → Prop
  | .finite trace finalState => Runs step initial trace finalState
  | .stopped trace finalState => Runs step initial trace finalState ∧ ¬ ∃ event next, step finalState event next
  | .infinite states events => states 0 = initial ∧ InfiniteRun step states events

/-- Transfer executions using agreement only on an inductive reachable region.
No bounded exploration or assumption about the interpretation of events. -/
theorem Runs.transfer_on_invariant {State Event : Type}
    {source target : State → Event → State → Prop} {region : State → Prop}
    (closed : ∀ s e t, source s e t → region s → region t)
    (transfer : ∀ s e t, region s → source s e t → target s e t)
    {initial finalState trace} (start : region initial) (run : Runs source initial trace finalState) :
    Runs target initial trace finalState := by
  induction run with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons (transfer _ _ _ start edge) (ih (closed _ _ _ edge start))

theorem InfiniteRun.invariant {State Event : Type} {step : State → Event → State → Prop}
    {region : State → Prop} {states : Nat → State} {events : Nat → Event}
    (closed : ∀ s e t, step s e t → region s → region t)
    (start : region (states 0)) (run : InfiniteRun step states events) : ∀ n, region (states n) := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih => exact closed _ _ _ (run n) ih

theorem produces_iff_of_agreement {State Event : Type}
    {original edited : State → Event → State → Prop} {region : State → Prop}
    (closed : ∀ s e t, original s e t → region s → region t)
    (agree : ∀ s e t, region s → (original s e t ↔ edited s e t))
    {initial} (start : region initial) :
    ∀ behavior, Produces original initial behavior ↔ Produces edited initial behavior := by
  have editedClosed : ∀ s e t, edited s e t → region s → region t :=
    fun s e t edge member => closed s e t ((agree s e t member).mpr edge) member
  have runs : ∀ trace finalState, Runs original initial trace finalState ↔ Runs edited initial trace finalState :=
    fun _ _ => ⟨fun run => run.transfer_on_invariant closed (fun s e t h => (agree s e t h).mp) start,
      fun run => run.transfer_on_invariant editedClosed (fun s e t h => (agree s e t h).mpr) start⟩
  intro behavior
  cases behavior with
  | finite trace finalState => exact runs trace finalState
  | stopped trace finalState =>
    constructor
    · rintro ⟨run, stopped⟩
      refine ⟨(runs trace finalState).mp run, ?_⟩
      rintro ⟨event, next, edge⟩
      exact stopped ⟨event, next, (agree _ _ _ (invariant closed start run)).mpr edge⟩
    · rintro ⟨run, stopped⟩
      have originalRun := (runs trace finalState).mpr run
      refine ⟨originalRun, ?_⟩
      rintro ⟨event, next, edge⟩
      exact stopped ⟨event, next, (agree _ _ _ (invariant closed start originalRun)).mp edge⟩
  | infinite states events =>
    constructor
    · rintro ⟨sameStart, run⟩
      refine ⟨sameStart, ?_⟩
      intro n
      exact (agree _ _ _ (run.invariant closed (sameStart ▸ start) n)).mp (run n)
    · rintro ⟨sameStart, run⟩
      refine ⟨sameStart, ?_⟩
      intro n
      exact (agree _ _ _ (run.invariant editedClosed (sameStart ▸ start) n)).mpr (run n)

end TransitionSystem
