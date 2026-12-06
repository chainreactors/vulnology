namespace CWE

/-- Outcomes describe the observable functionality of one selected operation.
They can include unavailable operations, failures and multiple permitted results. -/
structure PlatformBehavior (Platform Input Outcome : Type) where
  considered : Platform → Prop
  admissible : Input → Prop
  offers : Platform → Input → Outcome → Prop

def PlatformBehavior.varies (m : PlatformBehavior P I O) : Prop :=
  ∃ p q i o, m.considered p ∧ m.considered q ∧ m.admissible i ∧ m.offers p i o ∧ ¬ m.offers q i o

theorem PlatformBehavior.uniform_iff (m : PlatformBehavior P I O) :
    ¬ m.varies ↔ ∀ p q i o, m.considered p → m.considered q → m.admissible i →
      (m.offers p i o ↔ m.offers q i o) := by
  classical
  constructor
  · intro uniform p q i o hp hq hi
    constructor <;> intro h
    · exact Classical.byContradiction fun missing => uniform ⟨p, q, i, o, hp, hq, hi, h, missing⟩
    · exact Classical.byContradiction fun missing => uniform ⟨q, p, i, o, hq, hp, hi, h, missing⟩
  · rintro same ⟨p, q, i, o, hp, hq, hi, h, missing⟩
    exact missing ((same p q i o hp hq hi).mp h)

end CWE
