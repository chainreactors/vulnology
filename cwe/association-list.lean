namespace CWE

/-- CWE-462. Two entries in the actual ordered list have the same key. The
associated values may be equal. An erroneous downstream interpretation is a
possible consequence and requires its own evidence. -/
def DuplicateKeyInAssociativeList (entries : List (K × V)) : Prop :=
  ¬ (entries.map Prod.fst).Nodup

theorem duplicate_key_iff_positions (entries : List (K × V)) :
    DuplicateKeyInAssociativeList entries ↔
      ∃ i j : Fin entries.length, i < j ∧ (entries.get i).1 = (entries.get j).1 := by
  classical
  change (¬ (entries.map Prod.fst).Pairwise (· ≠ ·)) ↔ _
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  constructor
  · intro duplicate
    apply Classical.byContradiction
    intro absent
    apply duplicate
    intro i j hi hj earlier equal
    exact absent ⟨⟨i, hi⟩, ⟨j, hj⟩, earlier, equal⟩
  · rintro ⟨i, j, earlier, equal⟩ unique
    exact unique i j i.isLt j.isLt earlier equal

end CWE
