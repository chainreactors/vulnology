import Vulnology.CWE.CWE672OperationAfterRelease
import Vulnology.CWE.ResourceTrace

/-! CWE-825, Base. A dereferenced pointer was valid earlier and is invalid now.
Not every stale reference is dereferenced, or invalidated by free specifically. -/
namespace CWE

abbrev ExpiredPointerDereference (p : PointerValidity Resource Moment Pointer)
    (pointer : Pointer) (current : Moment) : Prop :=
  p.history.inScope (p.target pointer) current ∧ p.dereferences pointer current ∧
    ¬ p.valid pointer current ∧ ∃ earlier, p.history.before earlier current ∧ p.valid pointer earlier

theorem PointerValidity.expired_after_release {p : PointerValidity R T P} {pointer earlier freed current}
    (scope : p.history.inScope (p.target pointer) current) (used : p.dereferences pointer current)
    (wasValid : p.valid pointer earlier) (first : p.history.before earlier freed)
    (release : p.history.released (p.target pointer) freed) (second : p.history.before freed current)
    (retired : p.history.released (p.target pointer) freed → p.history.before freed current → ¬ p.valid pointer current) :
    ExpiredPointerDereference p pointer current :=
  ⟨scope, used, retired release second, earlier, p.history.transitive first second, wasValid⟩

theorem expiredPointer_with_invalidation_binding_implies_operationAfterRelease
    {p : PointerValidity Resource Moment Pointer} {pointer : Pointer} {current : Moment}
    (h : ExpiredPointerDereference p pointer current)
    (operation : p.dereferences pointer current → p.history.operates (p.target pointer) current)
    (invalidation : ¬ p.valid pointer current → ∃ earlier,
      p.history.before earlier current ∧ p.history.Invalidated (p.target pointer) earlier) :
    OperationAfterRelease p.history (p.target pointer) current :=
  ⟨h.1, operation h.2.1, invalidation h.2.2.1⟩

end CWE
