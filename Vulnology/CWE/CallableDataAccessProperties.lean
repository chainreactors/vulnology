import Vulnology.CWE.CallableDataAccess

namespace CWE.CallableDataAccess

private theorem foldMax_exceeds {α : Type} (values : List α) (score : α → Nat) (limit start : Nat) :
    limit < values.foldl (fun highest x => max highest (score x)) start ↔
      limit < start ∨ ∃ x ∈ values, limit < score x := by
  induction values generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    have split : limit < max start (score x) ↔ limit < start ∨ limit < score x := by omega
    simp only [split, List.mem_cons, exists_eq_or_imp, or_assoc]

/-- A per-resource excess always has an identifiable resource witness.
A large combined total alone does not identify such a resource. -/
theorem perResource_exceeds_iff {Key : Type} [DecidableEq Key]
    (resources : List (Resource Key)) (limit : Nat) :
    limit < accessCount .perResource resources ↔ ∃ r ∈ resources, limit < resources.count r := by
  simpa [accessCount] using foldMax_exceeds resources (fun r => resources.count r) limit 0

theorem perResource_le_combined {Key : Type} [DecidableEq Key] (resources : List (Resource Key)) :
    accessCount .perResource resources ≤ accessCount .combined resources := by
  apply Nat.le_of_not_gt
  intro excess
  obtain ⟨r, _, tooMany⟩ := (perResource_exceeds_iff resources _).mp excess
  exact Nat.not_lt_of_ge List.count_le_length tooMany

end CWE.CallableDataAccess
