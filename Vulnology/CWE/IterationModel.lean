import Vulnology.Theories.TraceExtension

/-! CWE-674 and CWE-835 describe different execution defects. Resource limits
are independent approval, not implementation-derived. An infinite-loop witness
contains an actual iteration at every natural position, and proves exit
unreachable from its reached entry over all finite executions. -/
namespace CWE

structure RecursionConsumption (Context State Event : Type) where
  inScope : Context → Prop
  initial : Context → State
  step : Context → State → Event → State → Prop
  recursiveAllocation : Context → State → Event → State → Nat → Prop
  consumed : State → Nat
  allowance : Context → Nat

def UncontrolledRecursion {Context State Event : Type} (m : RecursionConsumption Context State Event) (context : Context) : Prop :=
  m.inScope context ∧ ∃ trace before event after allocation,
    TransitionSystem.Runs (m.step context) (m.initial context) trace before ∧
    m.step context before event after ∧
    m.recursiveAllocation context before event after allocation ∧
    0 < allocation ∧ m.consumed after = m.consumed before + allocation ∧
    m.allowance context < m.consumed after

theorem controlledRecursion_excludes_excess {Context State Event : Type}
    {m : RecursionConsumption Context State Event} {context}
    (bounded : ∀ trace final, TransitionSystem.Runs (m.step context) (m.initial context) trace final →
      m.consumed final ≤ m.allowance context) : ¬ UncontrolledRecursion m context := by
  rintro ⟨_,trace,before,event,after,_,history,last,_,_,_,excess⟩
  exact Nat.not_lt_of_ge (bounded (trace ++ [event]) after (history.snoc last)) excess

theorem absentRecursiveAllocations_exclude_excess {Context State Event : Type}
    {m : RecursionConsumption Context State Event} {context}
    (absent : ∀ before event after amount,
      ¬ m.recursiveAllocation context before event after amount) : ¬ UncontrolledRecursion m context := by
  rintro ⟨_,_,before,event,after,amount,_,_,allocation,_,_,_⟩
  exact absent before event after amount allocation

theorem zeroRecursiveAllocations_exclude_excess {Context State Event : Type}
    {m : RecursionConsumption Context State Event} {context}
    (zero : ∀ before event after amount,
      m.recursiveAllocation context before event after amount → amount = 0) : ¬ UncontrolledRecursion m context := by
  rintro ⟨_,_,before,event,after,amount,_,_,allocation,positive,_,_⟩
  have := zero before event after amount allocation
  omega

structure LoopExecution (Context State Event : Type) where
  inScope : Context → Prop
  initial : Context → State
  step : Context → State → Event → State → Prop
  atLoop : Context → State → Prop
  iteration : Event → Prop
  exited : State → Prop

def LoopWithUnreachableExit {Context State Event : Type} (m : LoopExecution Context State Event) (context : Context) : Prop :=
  m.inScope context ∧ ∃ history entry,
    TransitionSystem.Runs (m.step context) (m.initial context) history entry ∧ m.atLoop context entry ∧
    (∃ states : Nat → State, ∃ events : Nat → Event,
      states 0 = entry ∧ ∀ n, m.step context (states n) (events n) (states (n+1)) ∧ m.iteration (events n)) ∧
    (∀ trace final, TransitionSystem.Runs (m.step context) entry trace final → ¬ m.exited final)

theorem no_infinite_natural_descent (measure : Nat → Nat)
    (decreases : ∀ n, measure (n+1) < measure n) : False := by
  have bounded : ∀ n, measure n + n ≤ measure 0 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := decreases n; omega
  have := bounded (measure 0 + 1)
  omega

theorem rankedIterations_exclude_unreachableExit {Context State Event : Type}
    {m : LoopExecution Context State Event} {context} (rank : State → Nat)
    (decreases : ∀ before event after,
      m.step context before event after → m.iteration event → rank after < rank before) :
    ¬ LoopWithUnreachableExit m context := by
  rintro ⟨_,_,_,_,_,⟨states,events,_,forever⟩,_⟩
  exact no_infinite_natural_descent (fun n => rank (states n))
    (fun n => decreases _ _ _ (forever n).1 (forever n).2)

end CWE
