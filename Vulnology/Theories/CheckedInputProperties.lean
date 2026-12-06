import Vulnology.Theories.CheckedInput

/-! Successful admission preserves the unique matching row from the original
input. These laws need no equality coherence assumption: a BEq match is kept
explicit. Consumers that need propositional key equality must supply LawfulBEq. -/
namespace CheckedInput

theorem lookupUnique_success_singleton {Error Key Value : Type} [BEq Key]
    {missing ambiguous : Error} {entries : List (Key × Value)} {key : Key}
    {value : Value}
    (actual : lookupUnique missing ambiguous key entries = .ok value) :
    ∃ entry, entries.filter (fun row => row.1 == key) = [entry] ∧
      entry.2 = value ∧ entry ∈ entries := by
  cases filtered : entries.filter (fun row => row.1 == key) with
  | nil => simp [lookupUnique, filtered] at actual
  | cons entry rest =>
      cases rest with
      | nil =>
          have same : entry.2 = value := by
            simpa [lookupUnique, filtered] using actual
          have present : entry ∈ entries :=
            (List.mem_filter.mp (show entry ∈ entries.filter (fun row => row.1 == key) by
              rw [filtered]; simp)).1
          exact ⟨entry, rfl, same, present⟩
      | cons next rest => simp [lookupUnique, filtered] at actual

theorem lookupUnique_success_mem {Error Key Value : Type} [BEq Key]
    {missing ambiguous : Error} {entries : List (Key × Value)} {key : Key}
    {value : Value}
    (actual : lookupUnique missing ambiguous key entries = .ok value) :
    ∃ entry ∈ entries, (entry.1 == key) = true ∧ entry.2 = value := by
  obtain ⟨entry, filtered, same, present⟩ := lookupUnique_success_singleton actual
  have matched : entry ∈ entries.filter (fun row => row.1 == key) := by
    rw [filtered]; simp
  exact ⟨entry, present, (List.mem_filter.mp matched).2, same⟩

theorem lookupUnique_success_exact {Error Key Value : Type} [BEq Key] [LawfulBEq Key]
    {missing ambiguous : Error} {entries : List (Key × Value)} {key : Key}
    {value : Value}
    (actual : lookupUnique missing ambiguous key entries = .ok value) :
    entries.filter (fun row => row.1 == key) = [(key, value)] ∧
      (key, value) ∈ entries := by
  obtain ⟨entry, filtered, same, present⟩ := lookupUnique_success_singleton actual
  have matched : entry ∈ entries.filter (fun row => row.1 == key) := by
    rw [filtered]; simp
  have keyMatches : entry.1 = key := by
    simpa using (List.mem_filter.mp matched).2
  have exactEntry : entry = (key, value) := Prod.ext keyMatches same
  exact ⟨filtered.trans (congrArg (fun row => [row]) exactEntry), exactEntry ▸ present⟩

end CheckedInput
