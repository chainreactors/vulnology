namespace CWE

theorem counted_entries_le_path [DecidableEq L] (events : List E) (counts : E → Bool)
    (steps : E → List L) (entry : L) (enters : ∀ e ∈ events, counts e = true → entry ∈ steps e) :
    events.countP counts ≤ (events.flatMap steps).count entry := by
  induction events with
  | nil => simp
  | cons e rest ih =>
    have tail := ih (fun x hx => enters x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.count_append, List.countP_cons]
    split
    · rename_i counted
      have positive := List.count_pos_iff.mpr (enters e (List.mem_cons_self) counted)
      omega
    · omega

end CWE
