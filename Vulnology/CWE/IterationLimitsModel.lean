import Vulnology.CWE.IterationModel

/-! A loop may terminate and still execute too many iterations. The approved
limit is independent of the implementation and observation fuel. Only actual
iteration events count; returns, errors and missing schedules do not. -/
namespace CWE

structure IterationLimit (Context State Event : Type) where
  inScope : Context → Prop
  initial : Context → State
  step : Context → State → Event → State → Prop
  counted : Event → Bool
  allowance : Context → Nat

def ExcessiveIteration {Context State Event : Type}
    (m : IterationLimit Context State Event) (context : Context) : Prop :=
  m.inScope context ∧ ∃ events final,
    TransitionSystem.Runs (m.step context) (m.initial context) events final ∧
    m.allowance context < events.countP m.counted

theorem boundedIterations_exclude_excess {Context State Event : Type}
    {m : IterationLimit Context State Event} {context}
    (bounded : ∀ events final,
      TransitionSystem.Runs (m.step context) (m.initial context) events final →
      events.countP m.counted ≤ m.allowance context) :
    ¬ ExcessiveIteration m context := by
  rintro ⟨_,events,final,actual,excess⟩
  exact Nat.not_lt_of_ge (bounded events final actual) excess

def IterationLimit.ofLoop {Context State Event : Type}
    (execution : LoopExecution Context State Event) (counted : Event → Bool)
    (allowance : Context → Nat) : IterationLimit Context State Event where
  inScope := execution.inScope
  initial := execution.initial
  step := execution.step
  counted := counted
  allowance := allowance

def IterationLimit.ofRecursion (execution : RecursionConsumption C S E) (counted : E → Bool)
    (allowance : C → Nat) : IterationLimit C S E :=
  ⟨execution.inScope, execution.initial, execution.step, counted, allowance⟩

theorem recursion_exceeds_counted_limit {execution : RecursionConsumption C S E} {context}
    (counted : E → Bool) (limit : C → Nat)
    (budget : execution.consumed (execution.initial context) + limit context ≤ execution.allowance context)
    (unitCost : ∀ before event after, execution.step context before event after →
      execution.consumed after ≤ execution.consumed before + (if counted event then 1 else 0))
    (excess : UncontrolledRecursion execution context) :
    ExcessiveIteration (IterationLimit.ofRecursion execution counted limit) context := by
  have bound {before events after} (run : TransitionSystem.Runs (execution.step context) before events after) :
      execution.consumed after ≤ execution.consumed before + events.countP counted := by
    induction run with
    | nil => simp
    | cons move _ ih =>
      have cost := unitCost _ _ _ move
      simp only [List.countP_cons]
      omega
  obtain ⟨scope, history, before, event, after, _, reached, step, _, _, _, over⟩ := excess
  have actual := reached.snoc step
  refine ⟨scope, history ++ [event], after, actual, ?_⟩
  change limit context < (history ++ [event]).countP counted
  have total := bound actual
  omega

/-- A true infinite execution exceeds every independently fixed finite bound.
The bridge requires the same real steps and exact iteration classification;
taxonomy alone supplies neither that binding nor an approved finite limit. -/
theorem unreachableLoop_exceeds_finite_iteration_limit {Context State Event : Type}
    {execution : LoopExecution Context State Event} {context}
    (counted : Event → Bool) (allowance : Context → Nat)
    (aligned : ∀ event, counted event = true ↔ execution.iteration event)
    (bad : LoopWithUnreachableExit execution context) :
    ExcessiveIteration (IterationLimit.ofLoop execution counted allowance) context := by
  rcases bad with ⟨scope,history,entry,reached,_,⟨states,events,start,forever⟩,_⟩
  have prefixes : ∀ n, ∃ trace,
      TransitionSystem.Runs (execution.step context) (execution.initial context) trace (states n) ∧
      n ≤ trace.countP counted := by
    intro n
    induction n with
    | zero => exact ⟨history,by simpa only [start] using reached,Nat.zero_le _⟩
    | succ n ih =>
        obtain ⟨trace,actual,count⟩ := ih
        have countedEvent := (aligned (events n)).mpr (forever n).2
        refine ⟨trace ++ [events n],actual.snoc (forever n).1,?_⟩
        simpa [countedEvent] using Nat.add_le_add_right count 1
  obtain ⟨trace,actual,count⟩ := prefixes (allowance context + 1)
  exact ⟨scope,trace,states (allowance context + 1),actual,by change allowance context < trace.countP counted; omega⟩

end CWE
