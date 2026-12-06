import VulnologyExamples.PortBindingExamples

namespace VulnologyTests.Proofs.PortBindingExamples

theorem case_605_permitted_pair : (
open CWE CWE.PortBindingPolicy CWE.PortBindingPolicy.Examples in MultipleBindsToSamePort approval false true
) :=
CWE.PortBindingPolicy.Examples.joint

theorem case_605_without_service_outcome : (
open CWE CWE.PortBindingPolicy CWE.PortBindingPolicy.Examples in MultipleBindsToSamePort approval false true ∧ ¬ noTraffic.discrepancy false true ()
) :=
CWE.PortBindingPolicy.Examples.allowed_without_service_discrepancy

theorem case_605_without_675 : (
open CWE CWE.PortBindingPolicy CWE.PortBindingPolicy.Examples in MultipleBindsToSamePort approval false true ∧ ¬ MultipleOperationsInSingleOperationContext (occurrences approval false true noneObserved (fun _ => True)) () () true
) :=
CWE.PortBindingPolicy.Examples.approval_without_occurrences

theorem case_605_repeatable : (
open CWE CWE.PortBindingPolicy CWE.PortBindingPolicy.Examples in ¬ MultipleOperationsInSingleOperationContext (occurrences approval false true actual (fun _ => False)) () () true
) :=
CWE.PortBindingPolicy.Examples.repeatable_reservations

theorem case_605_without_666 : (
open CWE CWE.PortBindingPolicy CWE.PortBindingPolicy.Examples in MultipleBindsToSamePort approval false true ∧ ¬ OperationInWrongPhase (phases approval false true actual (fun _ _ => True) (fun _ _ => False)) () true
) :=
CWE.PortBindingPolicy.Examples.approved_phase

end VulnologyTests.Proofs.PortBindingExamples
