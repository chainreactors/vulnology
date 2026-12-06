import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE143RecordDelimiters

/-! CWE-144, Variant. The approved parser reports a line boundary
on the same changed output, with valid nonempty source and output spans. -/
namespace CWE

abbrev LineDelimiterNeutralization
    (m : SyntaxBoundaries Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure .line input

theorem lineDelimiterNeutralization_implies_improperDelimiterNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (h : LineDelimiterNeutralization m input) : ImproperDelimiterNeutralization m input :=
  ⟨.line, trivial, h⟩

end CWE
