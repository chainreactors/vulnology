import Vulnology.CWE.SpecialElementUse

/-! Explicit semantic adapters, not catalogue-parent implications. -/
namespace CWE

/-- A parser-backed residual becomes the stronger existing syntax failure only
with the actual parsed event and the same wire's unintended interpretation. -/
theorem residual_with_parser_change_implies_syntax_failure
    {m : SpecialElementUse Input Wire Meaning Token} {input wire use start length}
    (scope : m.boundary.elements.flow.inScope input)
    (received : m.boundary.elements.received input)
    (residual : m.ResidualAt input wire use start length)
    (changed : SpecialElementChange m.boundary.elements input wire (m.boundary.parse wire).outcome)
    (event : use ∈ (m.boundary.parse wire).boundaries) :
    m.boundary.Failure use.role input :=
  ⟨scope,received,wire,use,start,length,changed,event,rfl,
    residual.2.1,residual.2.2.1,residual.2.2.2.1,
    residual.2.2.2.2.1,residual.2.2.2.2.2.1⟩

/-- Output-encoding failure additionally requires an interpretation and a real
structure discrepancy on this very output. Residual use alone supplies neither. -/
theorem residual_with_structure_change_implies_output_encoding
    {m : SpecialElementUse Input Wire Meaning Token}
    {encoding : OutputEncoding Input Wire Meaning Shape} {input wire use start length outcome}
    (same : encoding.flow = m.boundary.elements.flow)
    (scope : m.boundary.elements.flow.inScope input)
    (residual : m.ResidualAt input wire use start length)
    (interpreted : encoding.flow.interpret wire outcome)
    (changed : encoding.structureOf outcome ≠ some (encoding.intendedStructure input)) :
    ImproperOutputEncoding encoding input := by
  have inScopeProof : encoding.flow.inScope input := by rw [same]; exact scope
  have produced : encoding.flow.produced input wire := by rw [same]; exact residual.1
  exact ⟨inScopeProof,wire,outcome,produced,interpreted,changed⟩

end CWE
