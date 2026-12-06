import Vulnology.CWE.ResourceIdentifiers
import Vulnology.CWE.AssociationList

namespace CWE

/-- A duplicate key transfers to CWE-694 when the entries denote distinct
used resources in one possible assignment that requires that key to be unique. -/
theorem duplicate_key_of_distinct_used_resources {entries : List (K × V)}
    {m : ResourceIdentifiers C W R K} {c : C} {w : W}
    (duplicate : DuplicateKeyInAssociativeList entries) (possible : m.possible c w)
    (resource : Fin entries.length → R)
    (bind : ∀ i, m.used c w (resource i) ∧ m.named c w (resource i) (entries.get i).1)
    (distinct : ∀ i j, i < j → (entries.get i).1 = (entries.get j).1 → resource i ≠ resource j)
    (required : ∀ i, m.requiresUnique c (entries.get i).1) :
    UseOfMultipleResourcesWithDuplicateIdentifier m c := by
  obtain ⟨i, j, earlier, same⟩ := (duplicate_key_iff_positions entries).mp duplicate
  exact ⟨(entries.get i).1, w, required i, possible, resource i, resource j, distinct i j earlier same,
    (bind i).1, (bind i).2, (bind j).1, same ▸ (bind j).2⟩

end CWE
