import Vulnology.CWE.SystemFunctionIsolation
import Vulnology.CWE.MachineFunctionIsolation
import Vulnology.CWE.PlatformInvariance

namespace CWE.PlatformIsolation

theorem shared_exposes_implementation {S M D C : Type} {placement : SystemFunctionPlacement S M}
    (b : Encapsulation.Boundary D S C) (peer : S → C)
    (privateImpl : ∀ s, placement.inProduct s → placement.systemDependent s → b.mustHide (.implementation s) (peer s))
    (exposed : ∀ s, ¬ placement.standalone (placement.owner s) → b.exposed (.implementation s) (peer s))
    (bad : InsufficientIsolationOfSystemDependentFunctions placement) : InsufficientEncapsulation b := by
  obtain ⟨s, selected, dependent, shared⟩ := bad
  exact ⟨.implementation s, peer s, privateImpl s selected dependent, exposed s shared⟩

theorem machine_breach_exposes_detail {F D M C R : Type} {m : MachineFunctionIsolation F D M C R}
    (visible : ∀ f c r, m.forbidden f c r → m.reaches f c r →
      ∃ d, (m.details f).mustHide d c ∧ (m.details f).exposed d c)
    (bad : InsufficientEncapsulationOfMachineDependentFunctionality m) :
    ∃ f, m.used f ∧ m.machineDependent f ∧ InsufficientEncapsulation (m.details f) := by
  obtain ⟨f, used, dependent, detail | ⟨c, r, blocked, access⟩⟩ := bad
  · exact ⟨f, used, dependent, detail⟩
  · obtain ⟨d, required, seen⟩ := visible f c r blocked access
    exact ⟨f, used, dependent, d, c, required, seen⟩

theorem machine_breach_assumes_invariance {F D M C R P I O : Type} {m : MachineFunctionIsolation F D M C R}
    (behavior : F → PlatformBehavior P I O) (assumes guaranteed : F → Prop)
    (varying : ∀ f, m.machineDependent f → (behavior f).varies)
    (requiresUniform : ∀ f, m.used f → m.breached f → assumes f)
    (sound : ∀ f, guaranteed f → ¬ (behavior f).varies)
    (bad : InsufficientEncapsulationOfMachineDependentFunctionality m) :
    ∃ f, RelianceOnUnguaranteedBehavior (PlatformBehavior.reliance (m.used f) (assumes f) (guaranteed f)) () := by
  obtain ⟨f, used, dependent, breach⟩ := bad
  exact ⟨f, PlatformBehavior.varying_use used (requiresUniform f used breach) (sound f) (varying f dependent)⟩

/-- A module contains a platform-specific implementation and its caller.
The interface reveals no private detail, but architectural policy forbids this
direct call. The caller uses the actual result and does not assume invariance. -/
def internalDetail : Encapsulation.Boundary Unit Unit Unit := ⟨fun _ _ => True, fun _ _ => False⟩
def mixedPlacement : SystemFunctionPlacement Unit Unit := ⟨fun _ => True, fun _ => True, id, fun _ => False⟩
def publicOperation : MachineFunctionIsolation Unit Unit Unit Unit Unit :=
  ⟨fun _ => True, fun _ => True, fun _ => internalDetail, fun _ _ _ => True, fun _ _ _ => True⟩

theorem isolation_without_detail_or_assumption :
    InsufficientIsolationOfSystemDependentFunctions mixedPlacement ∧
    InsufficientEncapsulationOfMachineDependentFunctionality publicOperation ∧
    ¬ InsufficientEncapsulation internalDetail ∧
    ¬ RelianceOnUnguaranteedBehavior (PlatformBehavior.reliance True False False) () := by
  refine ⟨⟨(), trivial, trivial, id⟩, ⟨(), trivial, trivial, Or.inr ⟨(), (), trivial, trivial⟩⟩, ?_,
    PlatformBehavior.adapts_without_invariance _ _⟩
  rintro ⟨_, _, _, exposed⟩
  exact exposed

end CWE.PlatformIsolation
