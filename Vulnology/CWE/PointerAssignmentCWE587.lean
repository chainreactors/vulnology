import Vulnology.CWE.PointerAssignment

/-! CWE-587, Variant, Draft. An actual assignment of a specific fixed address,
excluding NULL/0. A dynamically resolved address is not a literal assignment
merely because this execution happened to obtain a particular address. -/
namespace CWE

abbrev FixedNonNullPointerAssignment (m : PointerLiteralAssignment Occurrence Pointer Address)
    (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ pointer address,
    m.assignsLiteral occurrence pointer address ∧ ¬ m.isNull address

theorem literalPointersAreNull_excludes_587
    {m : PointerLiteralAssignment Occurrence Pointer Address} {occurrence}
    (null : ∀ pointer address, m.assignsLiteral occurrence pointer address → m.isNull address) :
    ¬ FixedNonNullPointerAssignment m occurrence := by
  rintro ⟨_, pointer, address, actual, nonnull⟩
  exact nonnull (null pointer address actual)

end CWE
