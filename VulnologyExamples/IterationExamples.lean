import Vulnology.CWE.IterationProperties

namespace CWE.IterationExamples
open IterationRuntime

def request (input allowance budget : Nat) : Request := ⟨73,some input,some allowance,some budget⟩

theorem finite_recursion_674 : UncontrolledRecursion (recursionModel (.recursion .decreasing) 1) 2 := by
  refine ⟨True.intro,[.called 2 1 1],⟨.descend 1,[()]⟩,.called 1 0 2,⟨.descend 0,[(),()]⟩,1,
    .cons rfl (.nil _),rfl,⟨⟨1,0,2,rfl⟩,rfl⟩,by decide,rfl,by decide⟩

def ambientExcessLoop : RecursionConsumption Nat IterationRuntime.State Event :=
  { recursionModel (.loop .stationary) 1 with initial := fun input => ⟨.loop input 0,[(),()]⟩ }

theorem ambient_excess_without_recursive_call : ¬ UncontrolledRecursion ambientExcessLoop 1 := by
  rintro ⟨_,_,_,_,_,_,_,move,⟨⟨argument,child,depth,rfl⟩,_⟩,_,_,_⟩
  exact loop_step_no_call move

/-- A recursive tail transfer reuses an existing frame. This model accounts
only for its unchanged stack resource; it asserts no CPU-resource bound. -/
def reusedFrame : RecursionConsumption Unit (Nat × Nat) Unit where
  inScope := fun _ => True
  initial := fun _ => (2,0)
  step := fun _ before _ after => after = (before.1,before.2+1)
  recursiveAllocation := fun _ _ _ _ amount => amount = 0
  consumed := Prod.fst
  allowance := fun _ => 1

theorem zero_allocation_does_not_attribute_ambient_excess : ¬ UncontrolledRecursion reusedFrame () :=
  zeroRecursiveAllocations_exclude_excess (fun _ _ _ _ actual => actual)

theorem finite_recursion_actually_returns : evaluate (.recursion .decreasing) (request 2 1 6) =
    .ran ⟨⟨.done 2,[]⟩,[.called 2 1 1,.called 1 0 2,.base,.popped 0 1 1,.popped 1 2 0,.returned 2],none⟩ := rfl

theorem checked_error_retains_call : evaluate (.recursion .checked) (request 2 1 6) =
    .ran ⟨⟨.descend 1,[()]⟩,[.called 2 1 1],some (.depthLimit 2 1)⟩ := rfl

theorem growing_error_retains_allocations : evaluate (.recursion .stationary) (request 1 1 3) =
    .ran ⟨⟨.descend 1,[(),(),()]⟩,[.called 1 1 1,.called 1 1 2,.called 1 1 3],some .exhausted⟩ := rfl

theorem stationary_loop_budget_is_not_proof : evaluate (.loop .stationary) (request 1 1 3) =
    .ran ⟨⟨.loop 1 3,[]⟩,[.iteration 1 1 1,.iteration 1 1 2,.iteration 1 1 3],some .exhausted⟩ := rfl

theorem finite_loop_budget_also_exhausts : evaluate (.loop .decreasing) (request 2 1 1) =
    .ran ⟨⟨.loop 1 1,[]⟩,[.iteration 2 1 1],some .exhausted⟩ := rfl

/-- This nondeterministic loop has an actual endless iteration path, but its
other real branch exits. The stronger unreachable-exit claim must fail. -/
def alternativeExit : LoopExecution Unit Nat Bool where
  inScope := fun _ => True
  initial := fun _ => 0
  step := fun _ before event after => before = 0 ∧
    ((event = true ∧ after = 0) ∨ (event = false ∧ after = 1))
  atLoop := fun _ state => state = 0
  iteration := fun event => event = true
  exited := fun state => state = 1

theorem alternative_endless_path :
    ∃ states : Nat → Nat, ∃ events : Nat → Bool,
      states 0 = alternativeExit.initial () ∧
      ∀ n, alternativeExit.step () (states n) (events n) (states (n+1)) ∧ alternativeExit.iteration (events n) :=
  ⟨(fun _ => 0),(fun _ => true),rfl,fun _ => ⟨⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩⟩

theorem alternative_exit_excludes_835 : ¬ LoopWithUnreachableExit alternativeExit () := by
  rintro ⟨_,history,entry,_,atEntry,_,unreachable⟩
  change entry = 0 at atEntry
  subst entry
  exact unreachable [false] 1 (.cons ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩ (.nil _)) rfl

def unscheduled : LoopExecution Unit Unit Unit where
  inScope := fun _ => True
  initial := fun _ => ()
  step := fun _ _ _ _ => False
  atLoop := fun _ _ => True
  iteration := fun _ => True
  exited := fun _ => False

theorem absent_execution_is_not_835 : ¬ LoopWithUnreachableExit unscheduled () := by
  rintro ⟨_,_,_,_,_,⟨states,events,_,forever⟩,_⟩
  exact (forever 0).1

theorem missing_input_explicit : evaluate (.recursion .checked) ⟨73,none,some 2,some 6⟩ = .invalid .missingInput := rfl
theorem missing_allowance_explicit : evaluate (.recursion .checked) ⟨73,some 2,none,some 6⟩ = .invalid .missingAllowance := rfl
theorem missing_budget_explicit : evaluate (.loop .decreasing) ⟨73,some 2,some 2,none⟩ = .invalid .missingBudget := rfl
theorem denied_explicit : evaluate .deny (request 1 1 4) = .ran ⟨⟨.descend 1,[]⟩,[],some .denied⟩ := rfl
theorem unsupported_explicit : evaluate .unsupported (request 1 1 4) = .ran ⟨⟨.descend 1,[]⟩,[],some .unsupported⟩ := rfl
theorem invalid_state_explicit : step (.recursion .checked) 1 ⟨.loop 1 0,[]⟩ = .error .invalidState := rfl

theorem errors_preserve_history (history : List Audit) :
    (execute (fun req => present .actual (evaluate (.recursion .checked) req)) (request 2 1 6) history).2 =
    history ++ [⟨73,.executed (some (.depthLimit 2 1)) 1 1 none⟩] := rfl

theorem forged_report_keeps_actual_error :
    present (.forge 2) (evaluate (.recursion .checked) (request 2 1 6)) =
    ⟨.ran ⟨⟨.descend 1,[()]⟩,[.called 2 1 1],some (.depthLimit 2 1)⟩,some 2⟩ := rfl

end CWE.IterationExamples
