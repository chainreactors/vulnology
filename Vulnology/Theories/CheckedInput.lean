/-! Explicit input admission shared by interpreters. Missing values and
ambiguous keys retain caller-supplied errors; duplicate entries remain
ambiguous even when their values agree. No default value is synthesized. -/
namespace CheckedInput

def require {Error Value : Type} (missing : Error) : Option Value → Except Error Value
  | none => .error missing
  | some value => .ok value

def lookupUnique {Error Key Value : Type} [BEq Key]
    (missing ambiguous : Error) (key : Key) (entries : List (Key × Value)) : Except Error Value :=
  match entries.filter (fun entry => entry.1 == key) with
  | [] => .error missing
  | [entry] => .ok entry.2
  | _ => .error ambiguous

theorem lookupUnique_preserves_values {Error Key Value : Type} [BEq Key]
    {missing ambiguous : Error} {entries : List (Key × Value)} {key : Key}
    {value approved : Value}
    (all : ∀ entry ∈ entries, entry.2 = approved)
    (actual : lookupUnique missing ambiguous key entries = .ok value) : value = approved := by
  cases filtered : entries.filter (fun entry => entry.1 == key) with
  | nil => simp [lookupUnique, filtered] at actual
  | cons entry rest =>
      cases rest with
      | nil =>
          have same : entry.2 = value := by simpa [lookupUnique, filtered] using actual
          have present : entry ∈ entries :=
            (List.mem_filter.mp (show entry ∈ entries.filter (fun item => item.1 == key) by
              rw [filtered]; simp)).1
          exact same.symm.trans (all entry present)
      | cons next rest => simp [lookupUnique, filtered] at actual

end CheckedInput
