namespace CWE

/-- One data element, actor and reference context. The host justifies the
immutability assumption, original value and feasible interventions separately. -/
structure AssumedConstant (Input Value : Type) where
  fixed : Prop
  original : Value
  feasible : Input → Prop

namespace AssumedConstant

def changed (m : AssumedConstant I V) (observed : I → V → Prop) : Prop :=
  m.fixed ∧ ∃ i v, m.feasible i ∧ observed i v ∧ v ≠ m.original

theorem preserves {m : AssumedConstant I V} {observed : I → V → Prop}
    (same : ∀ i v, m.feasible i → observed i v → v = m.original) : ¬ m.changed observed := by
  rintro ⟨_,i,v,feasible,result,ne⟩
  exact ne (same i v feasible result)

end AssumedConstant

end CWE
