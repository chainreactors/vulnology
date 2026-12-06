import Vulnology.CWE.MeterTableSource
import Vulnology.CWE.AssociationList
import Vulnology.CWE.ResourceIdentifiers

namespace CWE.MeterTable

/-- For this lookup the one admitted assignment is the table used by the
actual call. A listed slot needs a recorded read to be a used resource. -/
abbrev Lookup.resources (r : Lookup) (p : Policy) : ResourceIdentifiers Unit Unit Nat String where
  possible := fun _ _ => True
  used := fun _ _ slot => slot ∈ r.used
  named := fun _ _ slot key => (key, slot) ∈ r.entries
  requiresUnique := fun _ key => p.unique = true ∧ key = p.name

def Lookup.usedFor (r : Lookup) (name : String) : List Nat :=
  r.used.filter (fun slot => (name, slot) ∈ r.entries)

theorem collision_iff (r : Lookup) (p : Policy) :
    UseOfMultipleResourcesWithDuplicateIdentifier (r.resources p) () ↔ p.unique = true ∧
      (r.usedFor p.name).any (fun a => (r.usedFor p.name).any (fun b => a != b)) = true := by
  simp only [List.any_eq_true, Lookup.usedFor, List.mem_filter, decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro ⟨_, _, ⟨required, rfl⟩, _, a, b, distinct, ua, na, ub, nb⟩
    exact ⟨required, a, ⟨ua, na⟩, b, ⟨ub, nb⟩, distinct⟩
  · rintro ⟨required, a, ⟨ua, na⟩, b, ⟨ub, nb⟩, distinct⟩
    exact ⟨p.name, (), ⟨required, rfl⟩, trivial, a, b, distinct, ua, na, ub, nb⟩

/-- Repeating an association-list entry can invoke the same resource twice.
A uniqueness requirement on resource identities still holds in this case. -/
theorem repeated_target_without_resource_collision (p : Policy) :
    let r : Lookup := ⟨[(p.name, 0), (p.name, 0)], [0, 0], [21, 21]⟩
    DuplicateKeyInAssociativeList r.entries ∧ ¬ UseOfMultipleResourcesWithDuplicateIdentifier (r.resources p) () := by
  dsimp only
  constructor
  · simp [DuplicateKeyInAssociativeList]
  · rw [collision_iff]
    simp [Lookup.usedFor]

end CWE.MeterTable
