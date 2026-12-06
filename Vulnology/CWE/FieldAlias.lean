import Vulnology.CWE.MemberVisibility
import Vulnology.CWE.MutableHandoff

namespace CWE

/-- One resolved field and method occurrence. A return can expose a writable
subobject of the private representation. Assignment instead concerns identity
of the actual array placed into this field and a public alias still held to it. -/
structure FieldAlias (Actor Object : Type) where
  methodVisibility : Option Encapsulation.Visibility
  fieldVisibility : Option Encapsulation.Visibility
  arrayTyped : Bool
  delivery : MutableHandoff.Delivery Actor Object
  assigned : Option Object
  publiclyHeld : Actor → Object → Prop

variable {A O : Type}

def PrivateDataStructureReturnedFromPublicMethod (e : FieldAlias A O) : Prop :=
  e.methodVisibility = some .publicAccess ∧ e.fieldVisibility = some .privateAccess ∧
    MutableHandoff.Violates .returned e.delivery (fun _ => True)

def PublicDataAssignedToPrivateArrayTypedField (e : FieldAlias A O) : Prop :=
  e.fieldVisibility = some .privateAccess ∧ e.arrayTyped = true ∧
    ∃ a o, e.assigned = some o ∧ e.publiclyHeld a o

theorem FieldAlias.independent_copy {e : FieldAlias A O}
    (separate : ∀ o, o ∈ e.delivery.original → o ∉ e.delivery.writable) :
    ¬ PrivateDataStructureReturnedFromPublicMethod e :=
  fun bad => MutableHandoff.isolated_excludes separate bad.2.2

theorem FieldAlias.unshared_assignment {e : FieldAlias A O}
    (isolated : ∀ a o, e.assigned = some o → ¬ e.publiclyHeld a o) :
    ¬ PublicDataAssignedToPrivateArrayTypedField e := by
  rintro ⟨_,_,a,o,stored,held⟩
  exact isolated a o stored held

end CWE
