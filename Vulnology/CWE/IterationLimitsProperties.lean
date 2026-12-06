import Vulnology.CWE.IterationLimitsRuntime
import Vulnology.CWE.IterationProperties
import Vulnology.Theories.CountedTransitions

namespace CWE.IterationLimitsRuntime

open IterationRuntime

theorem step_conserves {allowance before event after}
    (actual : Step (.loop .decreasing) allowance before event after) :
    (if counted event then 1 else 0) + rank after = rank before := by
  rcases before with ⟨control,stack⟩
  cases control <;> simp only [Step,step] at actual
  case loop remaining iterations =>
    cases remaining <;> simp only [step] at actual
    all_goals cases actual; simp [counted,rank] <;> omega
  all_goals cases actual

theorem run_count_bound {allowance input events final}
    (actual : TransitionSystem.Runs (Step (.loop .decreasing) allowance)
      (initial (.loop .decreasing) input) events final) :
    events.countP counted ≤ input := by
  have conserved := TransitionSystem.counted_runs_conserve_potential counted rank
    (fun _ _ _ => step_conserves) actual
  simp only [initial,rank] at conserved
  omega

theorem bounded_model_has_no_834 (input allowance : Nat) :
    ¬ ExcessiveIteration (model true allowance) input := by
  apply boundedIterations_exclude_excess
  intro events final actual
  cases actual with
  | nil => simp
  | @cons before next final event events move rest =>
      have legal : input ≤ allowance := by simpa [model] using move.1
      have allActual : TransitionSystem.Runs (Step (.loop .decreasing) allowance)
          (initial (.loop .decreasing) input) (event :: events) final := by
        apply TransitionSystem.simulation (project := id) (fun _ _ _ h => h.2)
          (TransitionSystem.Runs.cons move rest)
      exact Nat.le_trans (run_count_bound allActual) legal

theorem every_success_has_bounded_actual_iterations {request input allowance execution}
    (knownInput : request.input = some input) (knownAllowance : request.allowance = some allowance)
    (ran : evaluate request = .executed (.ran execution)) :
    execution.trace.countP counted ≤ allowance := by
  simp only [evaluate,knownInput,knownAllowance] at ran
  split at ran
  next legal =>
    have same : IterationRuntime.evaluate (.loop .decreasing) request = .ran execution := by
      exact Evaluation.executed.inj ran
    cases budget : request.budget with
    | none => simp [IterationRuntime.evaluate,knownInput,knownAllowance,budget] at same
    | some fuel =>
      have value := same
      simp only [IterationRuntime.evaluate,knownInput,knownAllowance,budget] at value
      have eqRun := IterationRuntime.Evaluation.ran.inj value
      obtain ⟨events,trace,actual⟩ := drive_sound (.loop .decreasing) allowance fuel
        (initial (.loop .decreasing) input) []
      change (drive (step (.loop .decreasing) allowance) fuel
        (initial (.loop .decreasing) input) []) = execution at eqRun
      rw [eqRun] at trace actual
      simp only [List.nil_append] at trace
      rw [trace]
      exact Nat.le_trans (run_count_bound actual) legal
  next illegal => cases ran

theorem all_legal_inputs_complete (input allowance budget occurrence : Nat)
    (legal : input ≤ allowance) (enough : input+1 ≤ budget) :
    ∃ events, evaluate ⟨occurrence,some input,some allowance,some budget⟩ =
      .executed (.ran ⟨⟨.done input,[]⟩,events,none⟩) ∧ events.length = input+1 := by
  obtain ⟨events,actual,length⟩ := loop_available input allowance budget occurrence enough
  exact ⟨events,by simpa [evaluate,legal] using congrArg Evaluation.executed actual,length⟩

theorem full_audit (operation request history) :
    execute operation request history =
      (operation request,history ++ [⟨request.occurrence,summary (operation request)⟩]) := rfl

end CWE.IterationLimitsRuntime
