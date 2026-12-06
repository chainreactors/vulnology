import Vulnology.CWE.FieldAlias

namespace VulnologyTests.Proofs.FieldAlias

theorem case_495_separated_objects : (
open CWE in ∀ {A O : Type} {e : FieldAlias A O}, (∀ o, o ∈ e.delivery.original → o ∉ e.delivery.writable) → ¬ PrivateDataStructureReturnedFromPublicMethod e
) :=
@CWE.FieldAlias.independent_copy

theorem case_496_unshared_array : (
open CWE in ∀ {A O : Type} {e : FieldAlias A O}, (∀ a o, e.assigned = some o → ¬ e.publiclyHeld a o) → ¬ PublicDataAssignedToPrivateArrayTypedField e
) :=
@CWE.FieldAlias.unshared_assignment

end VulnologyTests.Proofs.FieldAlias
