import Vulnology.Theories.TransitionSystem

/-! CWE-1322 separates the product design from the actual fixed code and its
blocking capability. `canBlock` is neutral between synchronous waits, expensive
computation and synchronous I/O; concrete adapters must justify it by execution.
The witness is a feasible invocation, not the current observed schedule. -/
namespace CWE

structure NonblockingContext (State Event Context Code : Type) where
  step : State → Event → State → Prop
  usesNonblockingModel : Context → Prop
  reliesOnSingleThread : Context → Prop
  containsCode : Context → Code → Prop
  invokedOnLoop : Context → Code → State → Event → State → Prop
  canBlock : Context → Code → State → Event → State → Prop

def BlockingCodeInNonblockingContext {State Event Context Code : Type}
    (p : NonblockingContext State Event Context Code)
    (context : Context) (initial : State) : Prop :=
  p.usesNonblockingModel context ∧ p.reliesOnSingleThread context ∧
    ∃ code events before event after, p.containsCode context code ∧
      TransitionSystem.Runs p.step initial events before ∧ p.step before event after ∧
      p.invokedOnLoop context code before event after ∧ p.canBlock context code before event after

theorem missing_nonblocking_design_excludes_1322
    {State Event Context Code : Type}
    (p : NonblockingContext State Event Context Code) (context initial)
    (absent : ¬ p.usesNonblockingModel context) :
    ¬ BlockingCodeInNonblockingContext p context initial := fun weakness => absent weakness.1

theorem missing_single_thread_design_excludes_1322
    {State Event Context Code : Type}
    (p : NonblockingContext State Event Context Code) (context initial)
    (absent : ¬ p.reliesOnSingleThread context) :
    ¬ BlockingCodeInNonblockingContext p context initial := fun weakness => absent weakness.2.1

theorem no_blocking_capability_excludes_1322
    {State Event Context Code : Type}
    (p : NonblockingContext State Event Context Code) (context initial)
    (absent : ∀ code before event after, ¬ p.canBlock context code before event after) :
    ¬ BlockingCodeInNonblockingContext p context initial := by
  rintro ⟨_,_,code,_,before,event,after,_,_,_,_,blocked⟩
  exact absent code before event after blocked

end CWE
