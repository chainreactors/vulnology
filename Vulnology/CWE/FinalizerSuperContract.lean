import Vulnology.CWE.FinalizerDelegation
import Vulnology.Mod.CallerSpecification

namespace CWE.FinalizerDelegation

/-- The authority independently specifies whether this declaration must
delegate. The observable outcome is the complete parent-call inventory. -/
def contract (d : FinalizerDelegation Site) (binding : CallerSpecification.Origin → Prop) :
    CallerSpecification.Model Unit Unit Unit (List Site) Unit where
  behavior _ := {
    inScope _ := d.finalizer = true
    specified _ _ _ := True
    performs _ _ _ actual := actual = d.parentCalls
    conforms _ _ _ actual := actual ≠ [] }
  required _ _ _ origin _ := binding origin

theorem contract_iff (d : FinalizerDelegation Site) (binding : CallerSpecification.Origin → Prop) :
    ImproperFollowingOfSpecificationByCaller (d.contract binding) () ↔
      FinalizerWithoutSuperFinalize d ∧ ∃ origin, binding origin := by
  constructor
  · rintro ⟨origin,_,scope,_,_,actual,⟨_,req⟩,observed,violation⟩
    change actual = d.parentCalls at observed
    subst actual
    exact ⟨⟨scope, Classical.byContradiction violation⟩, origin, req⟩
  · rintro ⟨⟨scope, noCall⟩, origin, req⟩
    exact ⟨origin, (), scope, (), (), d.parentCalls, ⟨trivial, req⟩, rfl, fun h => h noCall⟩

theorem no_contract (d : FinalizerDelegation Site) :
    ¬ ImproperFollowingOfSpecificationByCaller (d.contract (fun _ => False)) () :=
  SpecifiedBehavior.no_requirements_excludes_attribution (fun _ _ _ _ => id)

end CWE.FinalizerDelegation
