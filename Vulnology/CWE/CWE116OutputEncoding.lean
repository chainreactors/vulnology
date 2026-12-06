import Vulnology.CWE.MessageFlowModel

/-! CWE-116, Class. Missing/incorrect encoding or escaping fails to preserve
the intended structure of a message prepared for another component. -/
namespace CWE

abbrev ImproperOutputEncoding (e : OutputEncoding Input Wire Meaning Shape) (input : Input) : Prop :=
  e.flow.inScope input ∧ ∃ wire outcome, e.flow.produced input wire ∧
    e.flow.interpret wire outcome ∧ e.structureOf outcome ≠ some (e.intendedStructure input)

theorem outputEncoding_with_structure_binding_implies_improperNeutralization
    {e : OutputEncoding Input Wire Meaning Shape} {input : Input}
    (h : ImproperOutputEncoding e input)
    (binding : ∀ outcome, e.flow.SafeResult input outcome →
      e.structureOf outcome = some (e.intendedStructure input)) :
    ImproperNeutralization e.flow input := by
  rcases h.2 with ⟨wire, outcome, produced, interpreted, changed⟩
  exact ⟨h.1, wire, outcome, produced, interpreted, fun safe => changed (binding outcome safe)⟩

end CWE
