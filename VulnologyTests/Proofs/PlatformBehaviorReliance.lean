import Vulnology.CWE.PlatformBehaviorReliance

namespace VulnologyTests.Proofs.PlatformBehaviorReliance

theorem case_1102_representation_invariance_assumption : (
open CWE CWE.PlatformBehavior in ∀ {C P I O : Type} {depends : C → Prop} {layout : C → PlatformBehavior P I O} {used assumes guaranteed : Prop}, RelianceOnMachineDependentDataRepresentation used depends layout → assumes → (∀ c, depends c → guaranteed → ¬ (layout c).varies) → RelianceOnUnguaranteedBehavior (reliance used assumes guaranteed) ()
) :=
@CWE.PlatformBehavior.representation_parent

theorem case_1103_component_invariance_assumption : (
open CWE CWE.PlatformBehavior in ∀ {P I O : Type} {m : PlatformBehavior P I O} {used external guaranteed : Prop}, UseOfPlatformDependentThirdPartyComponent m used external → ∀ assumes : Prop, assumes → (guaranteed → ¬ m.varies) → RelianceOnUnguaranteedBehavior (reliance used assumes guaranteed) ()
) :=
@CWE.PlatformBehavior.component_parent

theorem platform_adaptive_consumer_boundary : (
open CWE CWE.PlatformBehavior in ∃ m : PlatformBehavior PlatformLayout.Target Unit Nat, UseOfPlatformDependentThirdPartyComponent m True True ∧ RelianceOnMachineDependentDataRepresentation True (fun _ : Unit => True) (fun _ => m) ∧ ¬ RelianceOnUnguaranteedBehavior (reliance True False False) ()
) :=
CWE.PlatformBehavior.adaptive_consumer_boundary

end VulnologyTests.Proofs.PlatformBehaviorReliance
