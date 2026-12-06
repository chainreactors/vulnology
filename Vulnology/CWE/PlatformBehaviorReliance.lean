import Vulnology.CWE.PlatformLayout
import Vulnology.CWE.PlatformInvariance

namespace CWE.PlatformBehavior

theorem component_parent {m : PlatformBehavior P I O} {used external guaranteed : Prop}
    (weak : UseOfPlatformDependentThirdPartyComponent m used external) (assumes : Prop)
    (required : assumes) (sound : guaranteed → ¬ m.varies) :
    RelianceOnUnguaranteedBehavior (reliance used assumes guaranteed) () :=
  varying_use weak.1 required sound weak.2.2

theorem representation_parent {depends : C → Prop} {layout : C → PlatformBehavior P I O}
    {used assumes guaranteed : Prop} (weak : RelianceOnMachineDependentDataRepresentation used depends layout)
    (required : assumes) (sound : ∀ c, depends c → guaranteed → ¬ (layout c).varies) :
    RelianceOnUnguaranteedBehavior (reliance used assumes guaranteed) () := by
  obtain ⟨ran, c, selected, variation⟩ := weak
  exact varying_use ran required (sound c selected) variation

/-- This consumer uses the measured size on each target and has no
invariance assumption. Both portability predicates hold in the same use. -/
theorem adaptive_consumer_boundary :
    ∃ m : PlatformBehavior PlatformLayout.Target Unit Nat,
      UseOfPlatformDependentThirdPartyComponent m True True ∧
      RelianceOnMachineDependentDataRepresentation True (fun _ : Unit => True) (fun _ => m) ∧
      ¬ RelianceOnUnguaranteedBehavior (reliance True False False) () := by
  let m := PlatformLayout.measured .both 12 24
  have varies : m.varies := (PlatformLayout.varies_iff _ _ _).mpr ⟨rfl, by decide⟩
  exact ⟨m, ⟨trivial, trivial, varies⟩, ⟨trivial, (), trivial, varies⟩, adapts_without_invariance _ _⟩

end CWE.PlatformBehavior
