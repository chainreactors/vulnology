import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SpecialElementValidity

/-! CWE-159, Class. Invalid special-element use in user-controlled input is
not managed correctly and changes the same downstream interpretation. -/
namespace CWE

abbrev ImproperInvalidSpecialElementHandling
    (m : SpecialElementValidity Input Wire Meaning) (input : Input) : Prop :=
  m.elements.flow.inScope input ∧ m.elements.received input ∧
    m.elements.externallyInfluenced input ∧ ∃ wire outcome,
      SpecialElementChange m.elements input wire outcome ∧ m.invalidUse input wire outcome

theorem improperInvalidSpecialElementHandling_implies_improperSpecialElementNeutralization
    {m : SpecialElementValidity Input Wire Meaning} {input}
    (h : ImproperInvalidSpecialElementHandling m input) :
    ImproperSpecialElementNeutralization m.elements input := by
  rcases h with ⟨scope, received, _, wire, outcome, changed, _⟩
  exact ⟨scope, received, wire, outcome, changed⟩

theorem neutralizedFlow_excludes_improperInvalidSpecialElementHandling
    {m : SpecialElementValidity Input Wire Meaning} {input}
    (safe : ¬ ImproperSpecialElementNeutralization m.elements input) :
    ¬ ImproperInvalidSpecialElementHandling m input :=
  fun h => safe (improperInvalidSpecialElementHandling_implies_improperSpecialElementNeutralization h)

end CWE
