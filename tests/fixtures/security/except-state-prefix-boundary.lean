/-! The second original action mutates and fails. The original List.forM keeps
that modified state and never executes the third action. This independent
fixture is not loaded by the reusable prefix properties. -/
namespace ExceptState.PrefixBoundary

private inductive Item where
  | first | failed | later

private def operation : Item → ExceptT Unit (StateM Nat) PUnit
  | .first => modify fun _ => 1
  | .failed => (modify fun _ => 2) >>= fun _ => throw ()
  | .later => modify fun _ => 3

theorem failed_item_retains_its_modified_state :
    StateT.run (ExceptT.run (operation .failed)) 1 = (.error (), 2) := by
  unfold operation
  rw [run_bind]
  rfl

theorem second_failure_stops_the_original_third_item :
    StateT.run (ExceptT.run
      ([Item.first, .failed, .later].forM operation)) 0 = (.error (), 2) := by
  apply (forM_failure_iff_prefix operation [Item.first, .failed, .later] 0 2 ()).mpr
  exact ⟨[Item.first], Item.failed, [Item.later], 1, rfl, rfl,
    failed_item_retains_its_modified_state⟩

theorem the_unvisited_third_item_would_change_the_retained_state :
    StateT.run (ExceptT.run (operation .later)) 2 = (.ok (), 3) := by
  rfl

theorem original_for_loop_has_the_same_complete_failure_result :
    StateT.run (ExceptT.run (show ExceptT Unit (StateM Nat) PUnit from do
      for item in [Item.first, .failed, .later] do
        operation item)) 0 = (.error (), 2) := by
  change StateT.run (ExceptT.run (forIn [Item.first, .failed, .later] PUnit.unit
    (fun item _ => operation item >>= fun _ => pure (ForInStep.yield PUnit.unit)))) 0 = _
  rw [forIn_yield_eq_forM]
  exact second_failure_stops_the_original_third_item

end ExceptState.PrefixBoundary
