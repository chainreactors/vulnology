namespace CWE

/-- An occurrence identifies one allocator call. The operand relation traces
the requested byte count to its effective size input. The result records the
logical extent the call actually obtained for that buffer. -/
structure MemorySizeInput (Occurrence Actor Buffer : Type) where
  supplied : Occurrence → Actor → Nat → Prop
  untrusted : Occurrence → Actor → Prop
  operandFrom : Occurrence → Nat → Buffer → Nat → Prop
  obtained : Occurrence → Buffer → Nat → Prop

def MemoryAllocationWithExcessiveSizeValue (m : MemorySizeInput C A B) (c : C) (b : B) (maximum : Nat) : Prop :=
  ∃ actor size bytes, m.supplied c actor size ∧ m.untrusted c actor ∧
    m.operandFrom c size b bytes ∧ m.obtained c b bytes ∧ maximum < bytes

theorem MemorySizeInput.within_limit {m : MemorySizeInput C A B} {c : C} {b : B} {maximum : Nat}
    (bounded : ∀ actor size bytes, m.supplied c actor size → m.untrusted c actor →
      m.operandFrom c size b bytes → m.obtained c b bytes → bytes ≤ maximum) :
    ¬ MemoryAllocationWithExcessiveSizeValue m c b maximum := by
  rintro ⟨actor, size, bytes, input, outside, operand, allocated, large⟩
  exact Nat.not_lt_of_ge (bounded actor size bytes input outside operand allocated) large

/-- An allocation failure supplies no completed extent, even if an excessive
operand was presented to the allocator. -/
theorem MemorySizeInput.failed {m : MemorySizeInput C A B} {c : C} {b : B}
    (failed : ∀ bytes, ¬ m.obtained c b bytes) (maximum : Nat) :
    ¬ MemoryAllocationWithExcessiveSizeValue m c b maximum :=
  fun ⟨_, _, bytes, _, _, _, allocated, _⟩ => failed bytes allocated

end CWE
