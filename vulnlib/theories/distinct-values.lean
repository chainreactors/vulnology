namespace DistinctValues

def containsTwo [DecidableEq α] : List α → Bool
  | [] => false
  | first :: rest => rest.any (· != first)

theorem sound [DecidableEq α] {values : List α} (two : containsTwo values = true) :
    ∃ a ∈ values, ∃ b ∈ values, a ≠ b := by
  cases values with
  | nil => contradiction
  | cons first rest =>
    obtain ⟨b, member, diff⟩ := List.any_eq_true.mp two
    exact ⟨first, .head _, b, .tail _ member, Ne.symm (bne_iff_ne.mp diff)⟩

theorem correct [DecidableEq α] {values : List α} :
    containsTwo values = true ↔ ∃ a ∈ values, ∃ b ∈ values, a ≠ b := by
  refine ⟨sound, ?_⟩
  rintro ⟨a, ha, b, hb, ne⟩
  cases values with
  | nil => cases ha
  | cons first rest =>
    apply List.any_eq_true.mpr
    have witness : ∀ s ∈ first :: rest, s ≠ first → ∃ t ∈ rest, (t != first) = true := by
      intro s member different
      exact ⟨s, (List.mem_cons.mp member).resolve_left different, bne_iff_ne.mpr different⟩
    by_cases same : a = first
    · exact witness b hb (fun h => ne (same.trans h.symm))
    · exact witness a ha same

end DistinctValues
