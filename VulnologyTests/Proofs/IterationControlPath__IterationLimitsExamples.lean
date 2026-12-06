import Vulnology.CWE.IterationControlPath
import VulnologyExamples.IterationLimitsExamples

namespace VulnologyTests.Proofs.IterationControlPath__IterationLimitsExamples

theorem case_834_finite_excess_visits_only_the_permitted_loop_entry : (
open CWE CWE.IterationLimitsRuntime CWE.IterationRuntime in
  let steps := fun event : Event => if counted event then [true] else []
  let permits := fun (_ : Nat) (path : List Bool) => false ∉ path
  ExcessiveIteration (model false 1) 2 ∧ ¬ InsufficientControlFlowManagement ((model false 1).observedPaths steps (fun _ => True) permits) 2
) :=
open CWE CWE.IterationLimitsRuntime in by
  refine ⟨CWE.IterationLimitsExamples.finite_excess, ?_⟩
  apply SpecifiedBehavior.conforming_performances_exclude_violation
  rintro _ _ path _ ⟨events, _, _, rfl⟩ forbidden
  obtain ⟨event, _, member⟩ := List.mem_flatMap.mp forbidden
  cases h : counted event <;> simp [h] at member

end VulnologyTests.Proofs.IterationControlPath__IterationLimitsExamples
