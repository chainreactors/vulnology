namespace CWE.SharedState

structure Comparison (Snapshot Store Key Value : Type) where
  mustAgree : Snapshot → Key → Store → Store → Prop
  read : Snapshot → Store → Key → Option Value

variable {Snapshot Store Key Value : Type}

def _root_.CWE.InconsistentSharedState (c : Comparison Snapshot Store Key Value) (s : Snapshot) : Prop :=
  ∃ key first second left right, first ≠ second ∧ c.mustAgree s key first second ∧
    c.read s first key = some left ∧ c.read s second key = some right ∧ left ≠ right

theorem consistent_reads {c : Comparison Snapshot Store Key Value} {s : Snapshot}
    (agrees : ∀ k a b, a ≠ b → c.mustAgree s k a b → c.read s a k = c.read s b k) :
    ¬ InconsistentSharedState c s := by
  rintro ⟨k, a, b, left, right, distinct, required, first, second, differs⟩
  exact differs (Option.some.inj (first.symm.trans ((agrees k a b distinct required).trans second)))

def pair {Key Value : Type} (required : Key → Prop) (primary replica : Key → Option Value) :
    Comparison Unit Bool Key Value where
  mustAgree _ k _ _ := required k
  read _ store := if store then replica else primary

theorem pair_iff {Key Value : Type} (required : Key → Prop) (primary replica : Key → Option Value) :
    InconsistentSharedState (pair required primary replica) () ↔
      ∃ k l r, required k ∧ primary k = some l ∧ replica k = some r ∧ l ≠ r := by
  constructor
  · rintro ⟨k, a, b, l, r, different, req, left, right, mismatch⟩
    cases a <;> cases b
    · exact False.elim (different rfl)
    · exact ⟨k, l, r, req, left, right, mismatch⟩
    · exact ⟨k, r, l, req, right, left, Ne.symm mismatch⟩
    · exact False.elim (different rfl)
  · rintro ⟨k, l, r, req, left, right, mismatch⟩
    exact ⟨k, false, true, l, r, by decide, req, left, right, mismatch⟩

end CWE.SharedState
