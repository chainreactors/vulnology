import Vulnology.Theories.CheckedInput

/-! Irrelevant append operations preserve the complete original unique-lookup
result, including missing and ambiguous errors. A matching new row is admitted
only after proving that no earlier matching row exists. -/
namespace CheckedInput

theorem lookupUnique_append_irrelevant {Error Key Value : Type} [BEq Key]
    (missing ambiguous : Error) (key : Key) (entries suffix : List (Key × Value))
    (irrelevant : ∀ entry ∈ suffix, (entry.1 == key) = false) :
    lookupUnique missing ambiguous key (entries ++ suffix) =
      lookupUnique missing ambiguous key entries := by
  have empty : suffix.filter (fun entry => entry.1 == key) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry present
    simp [irrelevant entry present]
  simp only [lookupUnique, List.filter_append, empty, List.append_nil]

theorem lookupUnique_append_singleton_irrelevant {Error Key Value : Type} [BEq Key]
    (missing ambiguous : Error) (key other : Key) (value : Value)
    (entries : List (Key × Value)) (different : (other == key) = false) :
    lookupUnique missing ambiguous key (entries ++ [(other, value)]) =
      lookupUnique missing ambiguous key entries := by
  apply lookupUnique_append_irrelevant
  intro entry present
  have same := List.mem_singleton.mp present
  subst entry
  exact different

theorem lookupUnique_fresh_singleton_append {Error Key Value : Type}
    [BEq Key] [LawfulBEq Key] (missing ambiguous : Error) (key : Key) (value : Value)
    (entries : List (Key × Value))
    (fresh : ∀ entry ∈ entries, (entry.1 == key) = false) :
    lookupUnique missing ambiguous key (entries ++ [(key, value)]) = .ok value := by
  have empty : entries.filter (fun entry => entry.1 == key) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry present
    simp [fresh entry present]
  simp [lookupUnique, List.filter_append, empty]

end CheckedInput
