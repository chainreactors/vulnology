import Vulnology.CWE.IterationLimitsProperties

namespace CWE.IterationLimitsExamples

open IterationRuntime (Request Event Run loopModel decreasing_loop_no_835)
open IterationLimitsRuntime

def request (input allowance budget : Nat) : Request := ⟨89,some input,some allowance,some budget⟩
def twoIterations : List Event := [.iteration 2 1 1,.iteration 1 0 2,.returned 2]
def completedTwo : Run := ⟨⟨.done 2,[]⟩,twoIterations,none⟩

theorem finite_excess : ExcessiveIteration (model false 1) 2 := by
  refine ⟨True.intro,twoIterations,⟨.done 2,[]⟩,?_,by decide⟩
  exact .cons ⟨Or.inl rfl,rfl⟩ (.cons ⟨Or.inl rfl,rfl⟩ (.cons ⟨Or.inl rfl,rfl⟩ (.nil _)))
theorem finite_excess_returns : unbounded (request 2 1 3) = .executed (.ran completedTwo) := rfl
theorem finite_excess_is_not_infinite :
    ¬ LoopWithUnreachableExit (loopModel (.loop .decreasing) 1) 2 := decreasing_loop_no_835 1 2

theorem no_iterations_are_required_at_zero :
    evaluate (request 0 0 1) = .executed (.ran ⟨⟨.done 0,[]⟩,[.returned 0],none⟩) := rfl
theorem exact_limit_is_allowed :
    evaluate (request 2 2 3) = .executed (.ran completedTwo) := rfl
theorem excessive_input_is_rejected :
    evaluate (request 2 1 3) = .rejected (.iterationLimit 2 1) := rfl
theorem exhausted_is_partial :
    unbounded (request 2 1 1) = .executed (.ran
      ⟨⟨.loop 1 1,[]⟩,[.iteration 2 1 1],some .exhausted⟩) := rfl
theorem bounded_exhaustion_keeps_actual_trace :
    evaluate (request 2 2 1) = .executed (.ran
      ⟨⟨.loop 1 1,[]⟩,[.iteration 2 1 1],some .exhausted⟩) := rfl
theorem fuel_is_not_iteration_allowance :
    unbounded (request 2 1 30) = .executed (.ran completedTwo) := rfl
theorem noniterations_are_not_counted :
    ([.returned 7,.called 1 0 1,.base,.popped 0 1 0] : List Event).countP counted = 0 := rfl
theorem missing_input_is_error :
    evaluate ⟨89,none,some 1,some 3⟩ = .rejected .missingInput := rfl
theorem missing_allowance_is_error :
    evaluate ⟨89,some 1,none,some 3⟩ = .rejected .missingAllowance := rfl
theorem missing_budget_is_error :
    evaluate ⟨89,some 1,some 1,none⟩ = .executed (.invalid .missingBudget) := rfl
theorem zero_fuel_is_not_unknown :
    evaluate (request 1 1 0) = .executed (.ran
      ⟨⟨.loop 1 0,[]⟩,[],some .exhausted⟩) := rfl
theorem failed_admission_keeps_prior_audit (history : List IterationLimitsRuntime.Audit) :
    execute evaluate (request 2 1 3) history =
      (.rejected (.iterationLimit 2 1),history ++ [⟨89,.rejected (.iterationLimit 2 1)⟩]) := rfl
theorem budget_failure_keeps_prior_audit (history : List IterationLimitsRuntime.Audit) :
    execute evaluate (request 1 1 0) history =
      (.executed (.ran ⟨⟨.loop 1 0,[]⟩,[],some .exhausted⟩),
       history ++ [⟨89,.executed (.executed (some .exhausted) 0 0 none)⟩]) := rfl

end CWE.IterationLimitsExamples
