/- A domain-neutral, labelled transition system. No observations are axioms.
   Runs describes arbitrary finite traces, not a fixed-length enumeration. -/
namespace TransitionSystem

inductive Runs {State Event : Type} (step : State → Event → State → Prop) :
    State → List Event → State → Prop where
  | nil (s) : Runs step s [] s
  | cons {s t u e events} : step s e t → Runs step t events u →
      Runs step s (e :: events) u

theorem invariant {State Event : Type} {step : State → Event → State → Prop}
    {safe : State → Prop}
    (preserves : ∀ s e t, step s e t → safe s → safe t)
    {s t events} (initial : safe s) (execution : Runs step s events t) : safe t := by
  induction execution with
  | nil => exact initial
  | cons move _ ih => exact ih (preserves _ _ _ move initial)

/- The implementation may have extra state; each concrete step is simulated
   by a policy step under an arbitrary state projection. -/
theorem simulation {Concrete Abstract Event : Type}
    {implementation : Concrete → Event → Concrete → Prop}
    {policy : Abstract → Event → Abstract → Prop} (project : Concrete → Abstract)
    (simulates : ∀ s e t, implementation s e t → policy (project s) e (project t))
    {s t events} (execution : Runs implementation s events t) :
    Runs policy (project s) events (project t) := by
  induction execution with
  | nil => exact .nil _
  | cons move _ ih => exact .cons (simulates _ _ _ move) ih

def Vulnerable {State Event : Type} (step : State → Event → State → Prop)
    (safe : State → Prop) (initial : State) : Prop :=
  ∃ events final, Runs step initial events final ∧ ¬ safe final

theorem invariant_excludes_violation {State Event : Type}
    {step : State → Event → State → Prop} {safe : State → Prop} {initial : State}
    (start : safe initial)
    (preserves : ∀ s e t, step s e t → safe s → safe t) :
    ¬ Vulnerable step safe initial := by
  rintro ⟨events, final, execution, violation⟩
  exact violation (invariant preserves start execution)

theorem refinement_excludes_violation {Concrete Abstract Event : Type}
    {implementation : Concrete → Event → Concrete → Prop}
    {policy : Abstract → Event → Abstract → Prop} {safe : Abstract → Prop}
    (project : Concrete → Abstract)
    (simulates : ∀ s e t, implementation s e t → policy (project s) e (project t))
    (preserves : ∀ s e t, policy s e t → safe s → safe t)
    {initial : Concrete} (start : safe (project initial)) :
    ¬ Vulnerable implementation (fun s => safe (project s)) initial := by
  rintro ⟨events, final, execution, violation⟩
  exact violation (invariant preserves start (simulation project simulates execution))

end TransitionSystem
