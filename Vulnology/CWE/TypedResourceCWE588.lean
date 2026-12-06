import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.TypedResourceCWE843

/-! CWE-588, Variant, Incomplete. Bind the actual non-structure target,
structure-pointer cast and later field access of that SAME cast result and
lifetime. A mere cast or a void pointer to a structure supplies no witness. -/
namespace CWE

abbrev NonstructurePointerFieldAccess
    (m : StructurePointerAccess Resource Moment TypeTag Access Cast Pointer Field)
    (original : Moment) (cast : Cast) (access : Access) : Prop :=
  ∃ resource kind originalType structureType castMoment current pointer field,
    m.resource.history.inScope resource current ∧
    m.resource.origin resource original kind originalType ∧ m.nonstructureType originalType ∧
    m.structureType structureType ∧
    m.resource.history.before original castMoment ∧ m.resource.history.before castMoment current ∧
    m.casts cast resource castMoment pointer originalType structureType ∧
    m.resource.accesses access resource current structureType ∧ m.resource.history.operates resource current ∧
    m.accessPointer access pointer ∧ m.field access field

/-- Classification as 843 additionally needs the very same access's approved
incompatibility. The Variant's descriptive shape alone is not that proof. -/
theorem nonstructureFieldAccess_with_incompatibility_implies_typeConfusion
    {m : StructurePointerAccess Resource Moment TypeTag Access Cast Pointer Field} {original cast access}
    (actual : NonstructurePointerFieldAccess m original cast access)
    (incompatible : ∀ resource kind originalType structureType castMoment current pointer,
      m.resource.origin resource original kind originalType →
      m.casts cast resource castMoment pointer originalType structureType →
      m.resource.accesses access resource current structureType →
      ¬ m.resource.compatible resource original originalType access structureType) :
    IncompatibleTypedResourceAccess m.resource original access := by
  rcases actual with ⟨resource, kind, originalType, structureType, castMoment, current, pointer, _,
    scope, origin, _, _, first, second, converted, used, operated, _, _⟩
  exact ⟨resource, kind, originalType, structureType, current, scope, origin,
    m.resource.history.transitive first second, used, operated,
    incompatible resource kind originalType structureType castMoment current pointer origin converted used⟩

end CWE
