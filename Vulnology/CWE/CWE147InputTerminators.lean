import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE146ExpressionDelimiters

/-! CWE-147, Variant. The approved parser reports a terminator boundary
on the same changed output, with valid nonempty source and output spans. -/
namespace CWE

abbrev InputTerminatorNeutralization
    (m : SyntaxBoundaries Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure .terminator input

theorem inputTerminatorNeutralization_implies_improperSpecialElementNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (h : InputTerminatorNeutralization m input) : ImproperSpecialElementNeutralization m.elements input :=
  syntaxBoundaryFailure_implies_improperSpecialElementNeutralization h

end CWE
