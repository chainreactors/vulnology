import Vulnology.CWE.BehaviorOrderRuntime

namespace CWE.BehaviorOrderRuntime

theorem halted_step_retains_everything (input behavior state reason)
    (halted : state.failure = some reason) : step input behavior state = state := by
  simp [step, halted]

theorem halted_run_retains_everything (input behaviors state reason)
    (halted : state.failure = some reason) : run input behaviors state = state := by
  induction behaviors with
  | nil => rfl
  | cons behavior rest induction => simpa [run, halted_step_retains_everything input behavior state reason halted] using induction

theorem every_evaluation_retains_history (operation request history) :
    execute operation request history =
      (operation request, history ++ [⟨request.occurrence, summarize (operation request)⟩]) := rfl

theorem missing_observations_are_distinct (program occurrence before) :
    (evaluate program ⟨occurrence, none, some true, some before⟩).state.failure = some .unknownOrder ∧
    (evaluate program ⟨occurrence, some .inspectFirst, none, some before⟩).state.failure = some .unknownInput ∧
    (evaluate program ⟨occurrence, some .inspectFirst, some true, none⟩).state.failure = some .unknownCell := by
  exact ⟨rfl, rfl, rfl⟩

theorem approved_valid_input_available (order reporting occurrence before) :
    (evaluate ⟨.approved, reporting⟩ ⟨occurrence, some order, some true, some before⟩).state.cell = some (before + 1) ∧
    (evaluate ⟨.approved, reporting⟩ ⟨occurrence, some order, some true, some before⟩).state.failure = none ∧
    (evaluate ⟨.approved, reporting⟩ ⟨occurrence, some order, some true, some before⟩).state.trace.length = 2 := by
  cases order <;> exact ⟨rfl, rfl, rfl⟩

theorem reporting_preserves_actual_execution (layout reporting request) :
    (evaluate ⟨layout, reporting⟩ request).state = (evaluate ⟨layout, .actual⟩ request).state := by
  cases request with
  | mk occurrence order input cell =>
    cases order <;> cases input <;> cases cell <;> rfl

theorem approved_order_conforms (reporting request)
    (known : request.order.isSome = true) :
    conforms ⟨.approved, reporting⟩ request Nat.lt := by
  cases request with
  | mk occurrence order input cell =>
    cases order with
    | none => simp at known
    | some order =>
      cases order <;> cases input <;> cases cell <;>
        simp [conforms, performed, evaluate, commands, approved, run, step, Event.behavior]
      all_goals
        rename_i input before
        cases input <;> simp_all [step, Event.behavior, or_imp, forall_and]

theorem approved_order_excludes_696 (reporting) :
    ¬ IncorrectBehaviorOrder (model ⟨.approved, reporting⟩) := by
  apply correct_product_order_excludes_incorrectBehaviorOrder
  intro request known _
  exact approved_order_conforms reporting request known

end CWE.BehaviorOrderRuntime
