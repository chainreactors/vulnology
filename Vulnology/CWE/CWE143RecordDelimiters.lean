import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE142ValueDelimiters

/-! CWE-143, Variant. The approved parser reports a record boundary
on the same changed output, with valid nonempty source and output spans. -/
namespace CWE

abbrev RecordDelimiterNeutralization
    (m : SyntaxBoundaries Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure .record input

theorem recordDelimiterNeutralization_implies_improperDelimiterNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (h : RecordDelimiterNeutralization m input) : ImproperDelimiterNeutralization m input :=
  ⟨.record, trivial, h⟩

end CWE
