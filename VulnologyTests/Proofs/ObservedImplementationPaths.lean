import Vulnology.CWE.ObservedImplementationPaths

namespace VulnologyTests.Proofs.ObservedImplementationPaths

theorem case_670_to_691_path_conformance_suffices_for_the_required_behavior : (
open CWE in ∀ {R B L : Type} {m : ControlFlowImplementation R B (List L)} {specified : R → Prop} {permits : R → List L → Prop},
  (∀ request, m.calculation.inScope request → specified request) →
  (∀ request behavior path, m.calculation.inScope request → m.calculation.produced request behavior →
    m.follows request behavior path → permits request path → m.calculation.correct request behavior) →
  AlwaysIncorrectControlFlowImplementation m → InsufficientControlFlowManagement (m.observedPaths specified permits) ()
) :=
@CWE.ControlFlowImplementation.incorrect_path_violates_specification

theorem case_670_wrong_result_on_the_only_permitted_return_path : (
open CWE in
  let run : ControlFlowImplementation Nat Nat (List Unit) := {
    calculation := ⟨fun _ => True, fun input output => output = input + 1, fun input output => output = input, fun _ _ _ => False⟩
    follows := fun _ _ path => path = [()] }
  AlwaysIncorrectControlFlowImplementation run ∧ ¬ InsufficientControlFlowManagement (run.observedPaths (fun _ => True) (fun _ path => path = [()])) ()
) :=
open CWE in by
  constructor
  · refine ⟨[()], ⟨0, 1, trivial, rfl, rfl⟩, ?_⟩
    intro input output _ produced _ correct
    change output = input + 1 at produced
    change output = input at correct
    omega
  · apply SpecifiedBehavior.conforming_performances_exclude_violation
    rintro _ _ path _ ⟨output, _, followed⟩
    exact followed

end VulnologyTests.Proofs.ObservedImplementationPaths
