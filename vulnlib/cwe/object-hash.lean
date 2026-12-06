namespace CWE

/-- The effective equality and hash methods refer to the same object state and
hashing configuration. Object equality is the product's equality operation. -/
def InconsistentObjectHash (equal : Object → Object → Bool) (code : Object → Hash)
    (a b : Object) : Prop := equal a b = true ∧ code a ≠ code b

namespace ObjectHash

/-- The same contract also applies to inherited or derived methods. Which
methods a class declares is insufficient to decide the contract. -/
theorem consistent_iff_lawful {A : Type} [BEq A] [Hashable A] :
    (∀ a b : A, ¬ InconsistentObjectHash (· == ·) hash a b) ↔ LawfulHashable A := by
  constructor
  · intro consistent
    refine ⟨fun a b equal => ?_⟩
    by_cases same : hash a = hash b
    · exact same
    · exact False.elim (consistent a b ⟨equal, same⟩)
  · intro law a b violation
    exact violation.2 (law.hash_eq a b violation.1)

theorem collision_excludes {eqv : A → A → Bool} {code : A → H} {a b}
    (collision : code a = code b) : ¬ InconsistentObjectHash eqv code a b :=
  fun violation => violation.2 collision

end ObjectHash
end CWE
