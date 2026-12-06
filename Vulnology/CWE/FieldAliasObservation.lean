import Vulnology.CWE.FieldAlias

namespace CWE.FieldAlias

/-- Object identifiers are ordinals observed by identity in one fresh JVM
sample. The independently reviewed caller can retain the actual input. -/
structure Observation where
  method : Encapsulation.Visibility
  field : Encapsulation.Visibility
  arrayTyped : Bool
  original : Nat
  returned : Option Nat
  assigned : Option Nat
  publicInput : Option Nat

def Observation.model (e : Observation) : FieldAlias Unit Nat where
  methodVisibility := some e.method
  fieldVisibility := some e.field
  arrayTyped := e.arrayTyped
  delivery := ⟨.returned,e.returned.map (fun _ => ()),[e.original],if e.arrayTyped then e.returned.toList else []⟩
  assigned := e.assigned
  publiclyHeld _ o := e.publicInput = some o

theorem Observation.return_iff (e : Observation) :
    PrivateDataStructureReturnedFromPublicMethod e.model ↔
    e.method = .publicAccess ∧ e.field = .privateAccess ∧ e.arrayTyped = true ∧ e.returned = some e.original := by
  cases e with
  | mk m f array orig returned assigned input =>
    cases array <;> cases returned <;>
      simp [PrivateDataStructureReturnedFromPublicMethod, model, MutableHandoff.Violates,
        MutableHandoff.Delivery.Shared, eq_comm, and_assoc]

theorem Observation.assignment_iff (e : Observation) :
    PublicDataAssignedToPrivateArrayTypedField e.model ↔
    e.field = .privateAccess ∧ e.arrayTyped = true ∧ e.assigned.isSome = true ∧ e.assigned = e.publicInput := by
  cases e with
  | mk m f array orig returned assigned input =>
    cases assigned <;> cases input <;>
      simp [PublicDataAssignedToPrivateArrayTypedField, model, eq_comm, and_assoc]

instance (e : Observation) : Decidable (PrivateDataStructureReturnedFromPublicMethod e.model) :=
  decidable_of_iff _ e.return_iff.symm
instance (e : Observation) : Decidable (PublicDataAssignedToPrivateArrayTypedField e.model) :=
  decidable_of_iff _ e.assignment_iff.symm

end CWE.FieldAlias
