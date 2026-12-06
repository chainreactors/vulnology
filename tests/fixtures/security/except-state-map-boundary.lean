/-! Reuse the complete existing PrefixBoundary actions in the same inline
source assembly. The real map returns a retained failure after the second
state change, even though executing the third original item would change it.
This fixture is not loaded by the reusable invariant rules. -/
namespace ExceptState.PrefixBoundary

theorem original_map_retains_second_failure_and_skips_third :
    StateT.run (ExceptT.run
      ([Item.first, .failed, .later].mapM operation)) 0 = (.error (), 2) := by
  rfl

/-- The generic rule applies to every item, including the failing action's
retained mutation. Its conclusion includes the actual first-failure result. -/
theorem original_map_preserves_the_all_outcome_state_bound :
    Preserves (fun state : Nat => state ≤ 3)
      ([Item.first, .failed, .later].mapM operation) := by
  apply preserves_mapM
  intro item
  cases item with
  | first =>
      exact preserves_modify _ _ (fun _ _ => by decide)
  | failed =>
      refine preserves_bind _ _ _ ?_ (fun _ => preserves_throw _ _)
      exact preserves_modify _ _ (fun _ _ => by decide)
  | later =>
      exact preserves_modify _ _ (fun _ _ => by decide)

theorem original_map_failure_does_not_roll_back_to_the_initial_state :
    StateT.run (ExceptT.run
      ([Item.first, .failed, .later].mapM operation)) 0 ≠ (.error (), 0) := by
  rw [original_map_retains_second_failure_and_skips_third]
  intro same
  have impossible : (2 : Nat) = 0 := congrArg Prod.snd same
  cases impossible

theorem original_map_failure_does_not_execute_the_remaining_item :
    StateT.run (ExceptT.run
      ([Item.first, .failed, .later].mapM operation)) 0 ≠ (.ok [(), (), ()], 3) := by
  rw [original_map_retains_second_failure_and_skips_third]
  intro same
  have impossible : Except.error () = (Except.ok [(), (), ()] : Except Unit (List PUnit)) :=
    congrArg Prod.fst same
  cases impossible

end ExceptState.PrefixBoundary
