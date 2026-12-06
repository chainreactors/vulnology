import Vulnology.CWE.IterationLimitsModel

namespace VulnologyTests.Proofs.IterationLimitsModel

theorem case_674_to_834_recursive_allocation_charged_to_counted_steps : (
open CWE in ∀ {C S E : Type} {execution : RecursionConsumption C S E} {context}
    (counted : E → Bool) (limit : C → Nat),
  execution.consumed (execution.initial context) + limit context ≤ execution.allowance context →
  (∀ before event after, execution.step context before event after →
    execution.consumed after ≤ execution.consumed before + (if counted event then 1 else 0)) →
  UncontrolledRecursion execution context → ExcessiveIteration (IterationLimit.ofRecursion execution counted limit) context
) :=
@CWE.recursion_exceeds_counted_limit

theorem case_674_one_recursive_frame_can_exceed_a_byte_budget_in_one_call : (
open CWE in
  let call : RecursionConsumption Unit Bool Unit := {
    inScope := fun _ => True, initial := fun _ => false, step := fun _ before _ after => before = false ∧ after = true,
    recursiveAllocation := fun _ before _ after bytes => before = false ∧ after = true ∧ bytes = 4,
    consumed := fun active => if active then 4 else 0, allowance := fun _ => 1 }
  UncontrolledRecursion call () ∧ ¬ ExcessiveIteration (IterationLimit.ofRecursion call (fun _ => true) (fun _ => 1)) ()
) :=
open CWE in by
  constructor
  · exact ⟨trivial, [], false, (), true, 4, .nil _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, rfl, by decide⟩
  · apply boundedIterations_exclude_excess
    intro events final actual
    cases actual with
    | nil => decide
    | cons move rest =>
      obtain ⟨_, rfl⟩ := move
      cases rest with
      | nil => exact Nat.le_refl 1
      | cons impossible _ => cases impossible.1

end VulnologyTests.Proofs.IterationLimitsModel
