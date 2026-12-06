import Vulnology.CWE.IterationRuntime

namespace CWE.IterationRuntime

theorem successful_step_running {program allowance before event after}
    (actual : Step program allowance before event after) : finished before = none := by
  rcases before with ⟨control,stack⟩
  cases control <;> simp only [finished]
  case done value => cases program <;> simp [Step,step] at actual

theorem drive_complete {program allowance start events final result fuel}
    (actual : TransitionSystem.Runs (Step program allowance) start events final)
    (done : finished final = some result) (enough : events.length ≤ fuel) (prior : List Event) :
    drive (step program allowance) fuel start prior = ⟨final,prior ++ events,none⟩ := by
  induction actual generalizing fuel prior with
  | nil => cases fuel <;> simp [drive,done]
  | @cons before next final event events move rest ih =>
      have running := successful_step_running move
      change step program allowance before = .ok (event,next) at move
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
          have sufficient : events.length ≤ fuel := by simpa using enough
          rw [drive,running,move]
          simpa [List.append_assoc] using ih done sufficient (prior ++ [event])

/-- Every budget outcome, including a first error or exhaustion, has a real
finite execution and retains exactly its executed trace after the old prefix. -/
theorem drive_sound (program allowance fuel start prior) :
    ∃ events, (drive (step program allowance) fuel start prior).trace = prior ++ events ∧
      TransitionSystem.Runs (Step program allowance) start events
        (drive (step program allowance) fuel start prior).state := by
  induction fuel generalizing start prior with
  | zero =>
      cases h : finished start <;> exact ⟨[],by simp [drive,h],by simpa [drive,h] using TransitionSystem.Runs.nil start⟩
  | succ fuel ih =>
      cases h : finished start with
      | some result => exact ⟨[],by simp [drive,h],by simpa [drive,h] using TransitionSystem.Runs.nil start⟩
      | none =>
          cases move : step program allowance start with
          | error reason => exact ⟨[],by simp [drive,h,move],by simpa [drive,h,move] using TransitionSystem.Runs.nil start⟩
          | ok pair =>
              rcases pair with ⟨event,next⟩
              obtain ⟨events,trace,reached⟩ := ih next (prior ++ [event])
              refine ⟨event :: events,?_,?_⟩
              · simpa [drive,h,move,List.append_assoc] using trace
              · simpa [drive,h,move] using TransitionSystem.Runs.cons move reached

theorem checked_step_bounded {allowance before event after}
    (actual : Step (.recursion .checked) allowance before event after)
    (bounded : before.stack.length ≤ allowance) : after.stack.length ≤ allowance := by
  rcases before with ⟨control,stack⟩
  cases control with
  | loop remaining iterations => simp [Step,step] at actual
  | done value => simp [Step,step] at actual
  | descend argument =>
      cases argument with
      | zero => simp [Step,step] at actual; rcases actual with ⟨rfl,rfl⟩; exact bounded
      | succ argument =>
          simp only [Step,step] at actual
          split at actual
          · contradiction
          · rename_i guarded
            simp only [Except.ok.injEq,Prod.mk.injEq] at actual
            rcases actual with ⟨_,rfl⟩
            change stack.length + 1 ≤ allowance
            have room : ¬ allowance < stack.length + 1 := by simpa using guarded
            omega
  | ascend value =>
      cases stack with
      | nil => simp [Step,step] at actual; rcases actual with ⟨rfl,rfl⟩; simp
      | cons frame stack =>
          cases frame
          simp [Step,step] at actual
          rcases actual with ⟨rfl,rfl⟩
          change stack.length + 1 ≤ allowance at bounded
          change stack.length ≤ allowance
          omega

theorem checked_no_674 (allowance input : Nat) :
    ¬ UncontrolledRecursion (recursionModel (.recursion .checked) allowance) input := by
  apply controlledRecursion_excludes_excess
  intro events final actual
  change TransitionSystem.Runs (Step (.recursion .checked) allowance) (initial (.recursion .checked) input) events final at actual
  exact TransitionSystem.invariant (safe := fun state : State => state.stack.length ≤ allowance)
    (fun _ _ _ move safe => checked_step_bounded move safe) (by simp [initial]) actual

/-- A finite recursive call returns to the exact original continuation stack.
The induction executes its push, nested call, and pop, rather than assuming a
mathematical recursive function computes the answer. -/
theorem checked_call_returns (input : Nat) (stack : List Unit) (allowance : Nat)
    (legal : input + stack.length ≤ allowance) :
    ∃ events, TransitionSystem.Runs (Step (.recursion .checked) allowance)
      ⟨.descend input,stack⟩ events ⟨.ascend input,stack⟩ ∧ events.length = 2*input+1 := by
  induction input generalizing stack with
  | zero =>
      exact ⟨[.base],.cons rfl (.nil _),rfl⟩
  | succ input ih =>
      have legalChild : input + (() :: stack).length ≤ allowance := by simp only [List.length_cons]; omega
      obtain ⟨events,actual,length⟩ := ih (() :: stack) legalChild
      have room : ¬ allowance < stack.length + 1 := by omega
      have call : Step (.recursion .checked) allowance ⟨.descend (input+1),stack⟩
          (.called (input+1) input (stack.length+1)) ⟨.descend input,() :: stack⟩ := by simp [Step,step,room]
      have pop : Step (.recursion .checked) allowance ⟨.ascend input,() :: stack⟩
          (.popped input (input+1) stack.length) ⟨.ascend (input+1),stack⟩ := rfl
      refine ⟨.called (input+1) input (stack.length+1) :: (events ++ [.popped input (input+1) stack.length]),
        .cons call (actual.snoc pop),?_⟩
      simp only [List.length_cons,List.length_append,List.length_singleton,List.length_nil,length]
      omega

theorem checked_available (input allowance budget occurrence : Nat)
    (legal : input ≤ allowance) (enough : 2*input+2 ≤ budget) :
    ∃ events, evaluate (.recursion .checked) ⟨occurrence,some input,some allowance,some budget⟩ =
      .ran ⟨⟨.done input,[]⟩,events,none⟩ ∧ events.length = 2*input+2 ∧
      TransitionSystem.Runs (Step (.recursion .checked) allowance)
        (initial (.recursion .checked) input) events ⟨.done input,[]⟩ := by
  obtain ⟨events,actual,length⟩ := checked_call_returns input [] allowance (by simpa using legal)
  have returned : Step (.recursion .checked) allowance ⟨.ascend input,[]⟩ (.returned input) ⟨.done input,[]⟩ := rfl
  have complete := actual.snoc returned
  have total : (events ++ [Event.returned input]).length = 2*input+2 := by simp [length]
  refine ⟨events ++ [Event.returned input],?_,total,complete⟩
  have fueled := drive_complete complete (result := input) rfl (fuel := budget) (by omega) []
  simpa [evaluate,run,initial] using congrArg Evaluation.ran fueled

theorem loop_iterations_decrease {allowance before event after}
    (actual : Step (.loop .decreasing) allowance before event after) (iteration : isIteration event) :
    rank after < rank before := by
  rcases before with ⟨control,stack⟩
  cases control <;> simp [Step,step] at actual
  case loop remaining count =>
    cases remaining with
    | zero => simp [Step,step] at actual; rcases actual with ⟨rfl,rfl⟩; exact False.elim iteration
    | succ remaining =>
        simp [Step,step] at actual
        rcases actual with ⟨rfl,rfl⟩
        simp [rank]

theorem decreasing_loop_no_835 (allowance input : Nat) :
    ¬ LoopWithUnreachableExit (loopModel (.loop .decreasing) allowance) input :=
  rankedIterations_exclude_unreachableExit rank (fun _ _ _ => loop_iterations_decrease)

theorem recursion_step_no_iteration {mode allowance before event after}
    (actual : Step (.recursion mode) allowance before event after) : ¬ isIteration event := by
  rcases before with ⟨control,stack⟩
  cases control with
  | loop remaining iterations => simp [Step,step] at actual
  | done value => simp [Step,step] at actual
  | descend argument =>
      cases argument with
      | zero => simp [Step,step] at actual; rcases actual with ⟨rfl,rfl⟩; simp [isIteration]
      | succ argument =>
          simp only [Step,step] at actual
          split at actual
          · contradiction
          · simp only [Except.ok.injEq,Prod.mk.injEq] at actual
            rcases actual with ⟨rfl,rfl⟩
            simp [isIteration]
  | ascend value =>
      cases stack with
      | nil => simp [Step,step] at actual; rcases actual with ⟨rfl,rfl⟩; simp [isIteration]
      | cons frame stack =>
          cases frame
          simp [Step,step] at actual
          rcases actual with ⟨rfl,rfl⟩
          simp [isIteration]

theorem recursion_no_835 (mode allowance input) :
    ¬ LoopWithUnreachableExit (loopModel (.recursion mode) allowance) input := by
  rintro ⟨_,_,_,_,_,⟨states,events,_,forever⟩,_⟩
  exact recursion_step_no_iteration (forever 0).1 (forever 0).2

theorem loop_step_no_call {mode allowance before argument child depth after}
    (actual : Step (.loop mode) allowance before (.called argument child depth) after) : False := by
  rcases before with ⟨control,stack⟩
  cases control <;> simp [Step,step] at actual
  case loop remaining iterations => cases remaining <;> simp [step] at actual

theorem loop_no_674 (mode allowance input) :
    ¬ UncontrolledRecursion (recursionModel (.loop mode) allowance) input := by
  rintro ⟨_,_,_,_,_,_,_,move,⟨⟨argument,child,depth,rfl⟩,_⟩,_,_,_⟩
  exact loop_step_no_call move

def RecursiveBound (input : Nat) (state : State) : Prop :=
  match state.control with
  | .descend argument => state.stack.length + argument ≤ input
  | .ascend _ | .done _ => state.stack.length ≤ input
  | .loop _ _ => False

theorem decreasing_recursion_preserves_bound {input allowance before event after}
    (actual : Step (.recursion .decreasing) allowance before event after)
    (bounded : RecursiveBound input before) : RecursiveBound input after := by
  rcases before with ⟨control,stack⟩
  cases control with
  | loop remaining iterations => simp [RecursiveBound] at bounded
  | done value => simp [Step,step] at actual
  | descend argument =>
      cases argument with
      | zero =>
          simp [Step,step] at actual
          rcases actual with ⟨rfl,rfl⟩
          simpa [RecursiveBound] using bounded
      | succ argument =>
          simp [Step,step] at actual
          rcases actual with ⟨rfl,rfl⟩
          simp [RecursiveBound] at *
          omega
  | ascend value =>
      cases stack with
      | nil => simp [Step,step] at actual; rcases actual with ⟨rfl,rfl⟩; simp [RecursiveBound]
      | cons frame stack =>
          cases frame
          simp [Step,step] at actual
          rcases actual with ⟨rfl,rfl⟩
          simp [RecursiveBound] at *
          omega

theorem legal_finite_recursion_no_674 (input allowance : Nat) (legal : input ≤ allowance) :
    ¬ UncontrolledRecursion (recursionModel (.recursion .decreasing) allowance) input := by
  apply controlledRecursion_excludes_excess
  intro events final actual
  have bounded : RecursiveBound input final := TransitionSystem.invariant (safe := RecursiveBound input)
    (fun _ _ _ move safe => decreasing_recursion_preserves_bound move safe)
    (by simp [RecursiveBound,recursionModel,initial]) actual
  rcases final with ⟨control,stack⟩
  cases control <;> simp [RecursiveBound] at bounded <;>
    change stack.length ≤ allowance <;> omega

theorem loop_returns (input iterations allowance : Nat) (stack : List Unit) :
    ∃ events, TransitionSystem.Runs (Step (.loop .decreasing) allowance)
      ⟨.loop input iterations,stack⟩ events ⟨.done (iterations+input),stack⟩ ∧ events.length = input+1 := by
  induction input generalizing iterations with
  | zero => exact ⟨[.returned iterations],by simpa using TransitionSystem.Runs.cons (rfl : Step (.loop .decreasing) allowance ⟨.loop 0 iterations,stack⟩ (.returned iterations) ⟨.done iterations,stack⟩) (.nil _),rfl⟩
  | succ input ih =>
      obtain ⟨events,actual,length⟩ := ih (iterations+1)
      have move : Step (.loop .decreasing) allowance ⟨.loop (input+1) iterations,stack⟩
          (.iteration (input+1) input (iterations+1)) ⟨.loop input (iterations+1),stack⟩ := rfl
      refine ⟨.iteration (input+1) input (iterations+1) :: events,?_,by simp [length]⟩
      have same : iterations + 1 + input = iterations + (input+1) := by omega
      rw [same] at actual
      exact TransitionSystem.Runs.cons move actual

theorem loop_available (input allowance budget occurrence : Nat) (enough : input+1 ≤ budget) :
    ∃ events, evaluate (.loop .decreasing) ⟨occurrence,some input,some allowance,some budget⟩ =
      .ran ⟨⟨.done input,[]⟩,events,none⟩ ∧ events.length = input+1 := by
  obtain ⟨events,actual,length⟩ := loop_returns input 0 allowance []
  refine ⟨events,?_,length⟩
  have complete := drive_complete actual (result := input) (by simp [finished]) (fuel := budget) (by omega) []
  simpa [evaluate,run,initial] using congrArg Evaluation.ran complete

theorem stationary_loop_never_exits {allowance input}
    (positive : 0 < input) {events final}
    (actual : TransitionSystem.Runs (Step (.loop .stationary) allowance)
      (initial (.loop .stationary) input) events final) : finished final = none := by
  have invariant : ∃ count, final.control = .loop input count := by
    apply TransitionSystem.invariant (safe := fun state : State => ∃ count, state.control = .loop input count) _
      (show ∃ count, (initial (.loop .stationary) input).control = .loop input count from ⟨0,rfl⟩) actual
    intro before event after move good
    obtain ⟨count,good⟩ := good
    rcases before with ⟨control,stack⟩
    simp only at good
    cases good
    cases input with
    | zero => omega
    | succ input =>
        simp [Step,step] at move
        rcases move with ⟨rfl,rfl⟩
        exact ⟨count+1,rfl⟩
  obtain ⟨count,same⟩ := invariant
  simp [finished,same]

theorem stationary_loop_835 (allowance input : Nat) (positive : 0 < input) :
    LoopWithUnreachableExit (loopModel (.loop .stationary) allowance) input := by
  refine ⟨True.intro,[],initial (.loop .stationary) input,.nil _,by simp [loopModel,initial,atLoop],?_,?_⟩
  · refine ⟨(fun n => ⟨.loop input n,[]⟩),(fun n => .iteration input input (n+1)),rfl,?_⟩
    intro n
    cases input with
    | zero => omega
    | succ input => exact ⟨rfl,True.intro⟩
  · intro events final actual
    have noExit := stationary_loop_never_exits positive actual
    simp [loopModel,noExit]

theorem stationary_recursion_prefix (allowance depth : Nat) :
    ∃ events, TransitionSystem.Runs (Step (.recursion .stationary) allowance)
      (initial (.recursion .stationary) 1) events ⟨.descend 1,List.replicate depth ()⟩ := by
  induction depth with
  | zero => exact ⟨[],.nil _⟩
  | succ depth ih =>
      obtain ⟨events,actual⟩ := ih
      refine ⟨events ++ [.called 1 1 (depth+1)],actual.snoc ?_⟩
      simp [Step,step,List.replicate_succ]

theorem stationary_recursion_674 (allowance : Nat) :
    UncontrolledRecursion (recursionModel (.recursion .stationary) allowance) 1 := by
  obtain ⟨events,actual⟩ := stationary_recursion_prefix allowance allowance
  refine ⟨True.intro,events,⟨.descend 1,List.replicate allowance ()⟩,.called 1 1 (allowance+1),
    ⟨.descend 1,() :: List.replicate allowance ()⟩,1,actual,?_,?_,by decide,?_,?_⟩
  · simp [recursionModel,Step,step]
  · exact ⟨⟨1,1,allowance+1,rfl⟩,rfl⟩
  · simp [recursionModel]
  · simp [recursionModel]

/-- A resumed call retains its actual existing continuation stack. The
independent allowance is unchanged even when that stack already exceeds it. -/
def resumedRecursionModel (program : Program) (allowance : Nat) (stack : List Unit) :
    RecursionConsumption Nat State Event :=
  { recursionModel program allowance with initial := fun input => ⟨.descend input,stack⟩ }

theorem preexisting_excess_recursion_674 (allowance : Nat) (stack : List Unit)
    (alreadyExcessive : allowance < stack.length) :
    UncontrolledRecursion (resumedRecursionModel (.recursion .stationary) allowance stack) 1 := by
  refine ⟨True.intro,[],⟨.descend 1,stack⟩,.called 1 1 (stack.length+1),⟨.descend 1,() :: stack⟩,1,
    .nil _,?_,⟨⟨1,1,stack.length+1,rfl⟩,rfl⟩,by decide,rfl,?_⟩
  · simp [resumedRecursionModel,recursionModel,Step,step]
  · change allowance < stack.length + 1
    omega

theorem complete_audit (operation request history) :
    (execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩] := rfl

end CWE.IterationRuntime
