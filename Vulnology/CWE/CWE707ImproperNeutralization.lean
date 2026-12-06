import Vulnology.CWE.Neutralization

/-! CWE-707, Pillar. A message crossing the approved upstream/downstream
boundary can be malformed or violate the required security properties. -/
namespace CWE

abbrev ImproperNeutralization (m : MessageFlow Input Wire Meaning) (input : Input) : Prop :=
  m.inScope input ∧ ∃ wire outcome,
    m.produced input wire ∧ m.interpret wire outcome ∧ ¬ m.SafeResult input outcome

theorem safeBoundary_excludes_improperNeutralization
    {m : MessageFlow Input Wire Meaning}
    (safe : ∀ input wire outcome, m.inScope input → m.produced input wire →
      m.interpret wire outcome → m.SafeResult input outcome)
    (input : Input) : ¬ ImproperNeutralization m input := by
  rintro ⟨scope, wire, outcome, produced, interpreted, violation⟩
  exact violation (safe input wire outcome scope produced interpreted)

end CWE
