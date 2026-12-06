import Vulnology.CWE.SynchronizationControlPath
import VulnologyExamples.SynchronizationExamples

namespace VulnologyTests.Proofs.SynchronizationControlPath__SynchronizationExamples

theorem case_662_and_691_overlap_at_a_forbidden_dispatch_prefix : (
open CWE CWE.SynchronizationRuntime CWE.SynchronizationInterpretation CWE.SynchronizationExamples in let p := protocol (step .missing) sharedTask
  let start := initial zeroCells
  let observe := fun (events : List Actor) (_ : Machine) => some (events.take 2)
  ImproperSynchronization p start ∧
  InsufficientControlFlowManagement (p.controlPaths observe (fun _ path => path ≠ [.first, .second])) start
) :=
open CWE CWE.SynchronizationRuntime CWE.SynchronizationInterpretation CWE.SynchronizationExamples in by
  refine ⟨missing_actual_overlap, trivial, (), (), [.first,.second], trivial, ?_, fun permitted => permitted rfl⟩
  exact ⟨[.first,.second], _, execute_runs .missing sharedTask [.first,.second] (initial zeroCells), rfl⟩

theorem case_662_permitted_dispatch_prefix_with_a_shared_resource_overlap : (
open CWE CWE.SynchronizationRuntime CWE.SynchronizationInterpretation CWE.SynchronizationExamples in let p := protocol (step .missing) sharedTask
  let start := initial zeroCells
  let observe := fun (events : List Actor) (_ : Machine) => some (events.take 2)
  ImproperSynchronization p start ∧
  ¬ InsufficientControlFlowManagement (p.controlPaths observe (fun _ path => path.length ≤ 2)) start
) :=
open CWE CWE.SynchronizationRuntime CWE.SynchronizationInterpretation CWE.SynchronizationExamples in by
  refine ⟨missing_actual_overlap, SpecifiedBehavior.conforming_performances_exclude_violation ?_⟩
  rintro _ _ path _ ⟨events, _, _, seen⟩
  have reading : events.take 2 = path := Option.some.inj seen
  rw [← reading]
  exact List.length_take_le _ _

theorem case_662_missing_control_path_observation : (
open CWE CWE.SynchronizationRuntime CWE.SynchronizationInterpretation CWE.SynchronizationExamples in let p := protocol (step .missing) sharedTask
  let start := initial zeroCells
  ImproperSynchronization p start ∧
  ¬ InsufficientControlFlowManagement (p.controlPaths (fun _ _ => (none : Option (List Actor)))
    (fun _ path => path ≠ [.first,.second])) start
) :=
open CWE CWE.SynchronizationRuntime CWE.SynchronizationInterpretation CWE.SynchronizationExamples in by
  refine ⟨missing_actual_overlap, SpecifiedBehavior.absent_performances_exclude_attribution ?_⟩
  rintro _ _ _ ⟨_, _, _, impossible⟩
  cases impossible

end VulnologyTests.Proofs.SynchronizationControlPath__SynchronizationExamples
