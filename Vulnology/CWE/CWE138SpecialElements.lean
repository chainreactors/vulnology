import Vulnology.CWE.MessageFlowModel

/-! CWE-138, Class. Upstream special elements can act as control/syntax at
the downstream interpreter instead of preserving the intended interpretation. -/
namespace CWE

abbrev SpecialElementChange (s : SpecialElementFlow Input Wire Meaning)
    (input : Input) (wire : Wire) (outcome : Option Meaning) : Prop :=
  s.flow.produced input wire ∧ s.special input wire ∧
    s.flow.interpret wire outcome ∧ ¬ s.intended input outcome

abbrev ImproperSpecialElementNeutralization
    (s : SpecialElementFlow Input Wire Meaning) (input : Input) : Prop :=
  s.flow.inScope input ∧ s.received input ∧ ∃ wire outcome,
    SpecialElementChange s input wire outcome

/-- A grammar change and a security violation are different claims. Bind the
intended interpretation to the independently supplied safety requirements. -/
theorem specialElements_with_safety_binding_imply_improperNeutralization
    {s : SpecialElementFlow Input Wire Meaning} {input : Input}
    (h : ImproperSpecialElementNeutralization s input)
    (binding : ∀ outcome, s.flow.SafeResult input outcome → s.intended input outcome) :
    ImproperNeutralization s.flow input := by
  rcases h.2.2 with ⟨wire, outcome, produced, _, interpreted, changed⟩
  exact ⟨h.1, wire, outcome, produced, interpreted, fun safe => changed (binding outcome safe)⟩

end CWE
