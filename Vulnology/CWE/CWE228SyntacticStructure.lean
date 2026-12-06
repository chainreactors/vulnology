import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxHandling

/-! CWE-228, Class. Input violates the associated syntactic specification and
actual handling does not meet its approved policy. Correct rejection is not an
error merely because the source structure was malformed. -/
namespace CWE

abbrev ImproperSyntacticStructureHandling (m : SyntaxHandling Input Wire Meaning) (input : Input) : Prop :=
  m.flow.inScope input ∧ m.received input ∧ ∃ wire outcome,
    m.flow.produced input wire ∧ m.flow.interpret wire outcome ∧
      ¬ m.wellFormed input wire ∧ ¬ m.intended input outcome

theorem correctSyntaxHandling_excludes_improperSyntacticStructureHandling
    {m : SyntaxHandling Input Wire Meaning} {input}
    (correct : ∀ wire outcome, m.flow.produced input wire → m.flow.interpret wire outcome →
      ¬ m.wellFormed input wire → m.intended input outcome) :
    ¬ ImproperSyntacticStructureHandling m input := by
  rintro ⟨_, _, wire, outcome, produced, interpreted, invalid, changed⟩
  exact changed (correct wire outcome produced interpreted invalid)

theorem syntacticStructureHandling_with_safety_binding_implies_improperNeutralization
    {m : SyntaxHandling Input Wire Meaning} {input}
    (h : ImproperSyntacticStructureHandling m input)
    (binding : ∀ outcome, m.flow.SafeResult input outcome → m.intended input outcome) :
    ImproperNeutralization m.flow input := by
  rcases h with ⟨scope, _, wire, outcome, produced, interpreted, _, changed⟩
  exact ⟨scope, wire, outcome, produced, interpreted, fun safe => changed (binding outcome safe)⟩

end CWE
