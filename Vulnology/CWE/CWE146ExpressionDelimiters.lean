import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE145SectionDelimiters

/-! CWE-146, Variant. The approved parser reports a expression boundary
on the same changed output, with valid nonempty source and output spans. -/
namespace CWE

abbrev ExpressionDelimiterNeutralization
    (m : SyntaxBoundaries Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure .expression input

theorem expressionDelimiterNeutralization_implies_improperDelimiterNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (h : ExpressionDelimiterNeutralization m input) : ImproperDelimiterNeutralization m input :=
  ⟨.expression, trivial, h⟩

end CWE
