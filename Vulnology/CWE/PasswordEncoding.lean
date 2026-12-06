import Vulnology.Mod.RepresentationTransformation

/-! CWE-261 binds the actual encoder's scheme and output through the existing
coding transformation. Weak/trivial mechanism is independent of password
strength, storage, readability or authorization. Source approval must bind
the concrete implementation and its parameters to this interpretation. -/
namespace CWE

structure PasswordEncoding (Occurrence Information Carrier Scheme Meaning : Type) where
  coding : CodingTransformation Occurrence Information (Carrier × Scheme) Meaning
  password : Information → Prop
  weakOrTrivial : Occurrence → Scheme → Carrier → Prop

abbrev WeakPasswordEncoding
    (m : PasswordEncoding Occurrence Information Carrier Scheme Meaning)
    (occurrence : Occurrence) : Prop :=
  m.coding.representation.transformation.inScope occurrence ∧
    m.coding.representation.transformation.Applied occurrence ∧
    m.coding.direction = .encode ∧
    m.password (m.coding.representation.transformation.input occurrence) ∧
    m.weakOrTrivial occurrence
      (m.coding.representation.transformation.output occurrence).2
      (m.coding.representation.transformation.output occurrence).1

theorem adequateActualEncoding_excludes_weakPasswordEncoding
    {m : PasswordEncoding Occurrence Information Carrier Scheme Meaning} {occurrence}
    (adequate : m.coding.representation.transformation.Applied occurrence →
      ¬ m.weakOrTrivial occurrence
        (m.coding.representation.transformation.output occurrence).2
        (m.coding.representation.transformation.output occurrence).1) :
    ¬ WeakPasswordEncoding m occurrence := by
  rintro ⟨_, applied, _, _, weak⟩
  exact adequate applied weak

end CWE
