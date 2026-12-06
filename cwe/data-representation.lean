namespace CWE

/-- Compare internal structures in one application context. The feasible
alternatives, required observable behavior and strict structural comparison
are independent inputs. The comparison can count relationships across objects. -/
structure DataRepresentation (Layout : Type) where
  used : Layout → Prop
  available : Layout → Prop
  preserves : Layout → Layout → Prop
  simpler : Layout → Layout → Prop
  irrefl : ∀ l, ¬ simpler l l
  trans : ∀ {x y z}, simpler x y → simpler y z → simpler x z

def DataRepresentation.measured {L : Type} (used available : L → Prop)
    (preserves : L → L → Prop) (measure : L → Option Nat) : DataRepresentation L where
  used := used
  available := available
  preserves := preserves
  simpler x y := ∃ low high, measure x = some low ∧ measure y = some high ∧ low < high
  irrefl := by
    rintro x ⟨low, high, left, right, less⟩
    rw [left] at right
    cases right
    exact Nat.lt_irrefl _ less
  trans := by
    rintro x y z ⟨low, mid, left, middle, lt₁⟩ ⟨mid', high, middle', right, lt₂⟩
    rw [middle] at middle'
    cases middle'
    exact ⟨low, high, left, right, Nat.lt_trans lt₁ lt₂⟩

def ExcessivelyComplexDataRepresentation (d : DataRepresentation L) (current : L) : Prop :=
  d.used current ∧ ∃ alternative, d.available alternative ∧
    d.preserves current alternative ∧ d.simpler alternative current

theorem DataRepresentation.distinct_alternative {d : DataRepresentation L} {current : L}
    (bad : ExcessivelyComplexDataRepresentation d current) :
    ∃ a, a ≠ current ∧ d.available a ∧ d.preserves current a ∧ d.simpler a current := by
  obtain ⟨_,a,available,equivalent,less⟩ := bad
  exact ⟨a, fun eq => d.irrefl current (eq ▸ less), available, equivalent, less⟩

theorem DataRepresentation.no_simpler {d : DataRepresentation L} {current : L}
    (minimal : ∀ alternative, d.available alternative → d.preserves current alternative →
      ¬ d.simpler alternative current) : ¬ ExcessivelyComplexDataRepresentation d current := by
  rintro ⟨_,a,available,preserves,simpler⟩
  exact minimal a available preserves simpler

end CWE
