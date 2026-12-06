import Vulnology.CWE.PlatformIsolationRelations

namespace VulnologyTests.Proofs.PlatformIsolationRelations

theorem case_1100_colocated_implementation_visible_to_peer : (
open CWE in ∀ {S M D C : Type} {placement : SystemFunctionPlacement S M} (b : Encapsulation.Boundary D S C) (peer : S → C), (∀ s, placement.inProduct s → placement.systemDependent s → b.mustHide (.implementation s) (peer s)) → (∀ s, ¬ placement.standalone (placement.owner s) → b.exposed (.implementation s) (peer s)) → InsufficientIsolationOfSystemDependentFunctions placement → InsufficientEncapsulation b
) :=
@CWE.PlatformIsolation.shared_exposes_implementation

theorem case_1105_forbidden_call_exposes_same_detail : (
open CWE in ∀ {F D M C R : Type} {m : MachineFunctionIsolation F D M C R}, (∀ f c r, m.forbidden f c r → m.reaches f c r → ∃ d, (m.details f).mustHide d c ∧ (m.details f).exposed d c) → InsufficientEncapsulationOfMachineDependentFunctionality m → ∃ f, m.used f ∧ m.machineDependent f ∧ InsufficientEncapsulation (m.details f)
) :=
@CWE.PlatformIsolation.machine_breach_exposes_detail

theorem case_1105_same_consumer_requires_invariance : (
open CWE in ∀ {F D M C R P I O : Type} {m : MachineFunctionIsolation F D M C R} (behavior : F → PlatformBehavior P I O) (assumes guaranteed : F → Prop), (∀ f, m.machineDependent f → (behavior f).varies) → (∀ f, m.used f → m.breached f → assumes f) → (∀ f, guaranteed f → ¬ (behavior f).varies) → InsufficientEncapsulationOfMachineDependentFunctionality m → ∃ f, RelianceOnUnguaranteedBehavior (PlatformBehavior.reliance (m.used f) (assumes f) (guaranteed f)) ()
) :=
@CWE.PlatformIsolation.machine_breach_assumes_invariance

theorem module_isolation_without_hidden_detail_or_uniformity : (
open CWE CWE.PlatformIsolation in InsufficientIsolationOfSystemDependentFunctions mixedPlacement ∧ InsufficientEncapsulationOfMachineDependentFunctionality publicOperation ∧ ¬ InsufficientEncapsulation internalDetail ∧ ¬ RelianceOnUnguaranteedBehavior (PlatformBehavior.reliance True False False) ()
) :=
CWE.PlatformIsolation.isolation_without_detail_or_assumption

end VulnologyTests.Proofs.PlatformIsolationRelations
