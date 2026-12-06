import Vulnology.CWE.AssociationResourceIdentity

namespace VulnologyTests.Proofs.AssociationResourceIdentity

theorem case_462_distinct_used_objects : (
open CWE in ∀ {K V C W R : Type} {entries : List (K × V)} {m : ResourceIdentifiers C W R K} {c w}, DuplicateKeyInAssociativeList entries → m.possible c w → ∀ resource : Fin entries.length → R, (∀ i, m.used c w (resource i) ∧ m.named c w (resource i) (entries.get i).1) → (∀ i j, i < j → (entries.get i).1 = (entries.get j).1 → resource i ≠ resource j) → (∀ i, m.requiresUnique c (entries.get i).1) → UseOfMultipleResourcesWithDuplicateIdentifier m c
) :=
CWE.duplicate_key_of_distinct_used_resources

end VulnologyTests.Proofs.AssociationResourceIdentity
