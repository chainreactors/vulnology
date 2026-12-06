import Vulnology.CWE.CWE675SingleOperation
import Vulnology.Mod.CallerSpecification

namespace CWE.OperationContext

/-- One observed resource, operation and occurrence. Each authority/specification
pair must independently require this exact once-only rule in the selected context. -/
def caller (c : OperationContext R O T) (r : R) (op : O)
    (requiresOnce : CallerSpecification.Origin → S → Prop) : CallerSpecification.Model T Unit Unit T S where
  behavior _ := {
    inScope := fun _ => True
    specified := fun _ _ _ => c.onceOnly r op
    performs := fun t _ _ actual => actual = t ∧ c.performs r op actual
    conforms := fun _ _ _ actual => ∀ other, c.performs r op other → other = actual }
  required := fun _ _ _ origin standard => requiresOnce origin standard

theorem onceOnly_caller_iff (c : OperationContext R O T) (r : R) (op : O) (t : T)
    (required : CallerSpecification.Origin → S → Prop) :
    ImproperFollowingOfSpecificationByCaller (c.caller r op required) t ↔
      MultipleOperationsInSingleOperationContext c r op t ∧ ∃ source spec, required source spec := by
  classical
  constructor
  · rintro ⟨source, spec, _, _, _, _, ⟨once, cited⟩, ⟨rfl, call⟩, contrary⟩
    change ¬ (∀ other, c.performs r op other → other = _) at contrary
    obtain ⟨other, witness⟩ := Classical.not_forall.mp contrary
    obtain ⟨performed, distinct⟩ := Classical.not_imp.mp witness
    exact ⟨⟨once, call, other, distinct, performed⟩, source, spec, cited⟩
  · rintro ⟨⟨once, call, other, distinct, performed⟩, source, spec, cited⟩
    exact ⟨source, spec, trivial, (), (), t, ⟨once, cited⟩, ⟨rfl, call⟩, fun h => distinct (h other performed)⟩

theorem no_applicable_onceOnly_requirement (c : OperationContext R O T) (r : R) (op : O) (t : T)
    (required : CallerSpecification.Origin → S → Prop) (absent : ∀ source spec, ¬ required source spec) :
    ¬ ImproperFollowingOfSpecificationByCaller (c.caller r op required) t := by
  apply SpecifiedBehavior.no_requirements_excludes_attribution
  exact fun _ _ => absent

end CWE.OperationContext
