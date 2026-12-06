import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.TypedResource

/-! CWE-843, Base, Incomplete. A resource actually allocated OR initialized
under one type is later actually accessed using an incompatible interpretation.
Same-name types can be incompatible in the approved context; distinct types
can be compatible. No cast, type inequality, exploit or bad value is required. -/
namespace CWE

abbrev IncompatibleTypedResourceAccess
    (m : TypedResource Resource Moment TypeTag Access) (original : Moment) (access : Access) : Prop :=
  ∃ resource kind originalType accessedType current,
    m.history.inScope resource current ∧ m.origin resource original kind originalType ∧
    m.history.before original current ∧ m.accesses access resource current accessedType ∧
    m.history.operates resource current ∧ ¬ m.compatible resource original originalType access accessedType

theorem compatibleActualResourceAccesses_exclude_typeConfusion
    {m : TypedResource Resource Moment TypeTag Access} {original access}
    (compatible : ∀ resource kind originalType accessedType current,
      m.origin resource original kind originalType → m.accesses access resource current accessedType →
      m.compatible resource original originalType access accessedType) :
    ¬ IncompatibleTypedResourceAccess m original access := by
  rintro ⟨resource, kind, originalType, accessedType, current, _, origin, _, actual, _, wrong⟩
  exact wrong (compatible resource kind originalType accessedType current origin actual)

end CWE
