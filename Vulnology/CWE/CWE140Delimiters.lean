import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.SyntaxBoundaries

/-! CWE-140, Base. An actual delimiter in the downstream grammar changes the
interpretation, with a trace to this input. Input termination is a separate role. -/
namespace CWE

abbrev ImproperDelimiterNeutralization
    (m : SyntaxBoundaries Input Wire Meaning Token) (input : Input) : Prop :=
  ∃ role, role.IsDelimiter ∧ m.Failure role input

theorem improperDelimiterNeutralization_implies_improperSpecialElementNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (h : ImproperDelimiterNeutralization m input) :
    ImproperSpecialElementNeutralization m.elements input := by
  rcases h with ⟨_, _, failure⟩
  exact syntaxBoundaryFailure_implies_improperSpecialElementNeutralization failure

end CWE
