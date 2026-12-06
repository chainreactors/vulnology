/-! A retained failed state separates all-outcome invariants from assertions
about successful runs. This fixture uses only the original standard action and
is not a dependency of the reusable invariant properties. -/
namespace ExceptState.InvariantBoundary

private def mutateThenFail : ExceptT Unit (StateM Nat) Unit :=
  (modify fun _ => 1) >>= fun _ => throw ()

theorem actual_failure_retains_modified_state :
    StateT.run (ExceptT.run mutateThenFail) 0 = (.error (), 1) := by
  unfold mutateThenFail
  rw [run_bind]
  rfl

theorem success_only_allows_retained_failed_state :
    SuccessPreserves (fun state : Nat => state = 0) mutateThenFail := by
  intro before _ value after actual
  unfold mutateThenFail at actual
  rw [run_bind] at actual
  change ((Except.error () : Except Unit Unit), 1) = (.ok value, after) at actual
  cases actual

theorem all_outcomes_reject_retained_failed_state :
    ¬ Preserves (fun state : Nat => state = 0) mutateThenFail := by
  intro preserved
  have zero := preserved 0 rfl
  change (StateT.run (ExceptT.run mutateThenFail) 0).2 = 0 at zero
  rw [actual_failure_retains_modified_state] at zero
  cases zero

end ExceptState.InvariantBoundary
