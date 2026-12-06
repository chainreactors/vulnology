import Vulnology.Mod.SyntaxHandling
import Vulnology.Mod.ExceptionalHandling

namespace CWE.SyntaxHandling

def management (m : SyntaxHandling Input Wire Meaning) (unusual anticipated : Input → Wire → Prop) :
    ExceptionalConditionManagement Input Wire Meaning where
  handling := {
    inScope := m.flow.inScope
    reached := m.received
    unusual := unusual
    holds input wire := m.flow.produced input wire ∧ ¬ m.wellFormed input wire
    responded input wire outcome := m.flow.produced input wire ∧ m.flow.interpret wire outcome
    intended input _ outcome := m.intended input outcome }
  anticipated := anticipated

theorem improperSyntax_implies_exceptionalManagementFailure {m : SyntaxHandling Input Wire Meaning}
    {unusual anticipated : Input → Wire → Prop} {input}
    (bad : ImproperSyntacticStructureHandling m input)
    (classify : ∀ wire, m.flow.produced input wire → ¬ m.wellFormed input wire → unusual input wire) :
    ImproperExceptionalConditionManagement (m.management unusual anticipated) input := by
  obtain ⟨scope, received, wire, outcome, produced, interpreted, malformed, wrong⟩ := bad
  apply improperExceptionalHandling_implies_improperExceptionalManagement
  exact ⟨scope, received, wire, outcome, classify wire produced malformed, ⟨produced, malformed⟩,
    ⟨produced, interpreted⟩, wrong⟩

end CWE.SyntaxHandling
