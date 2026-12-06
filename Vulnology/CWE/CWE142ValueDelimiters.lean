import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE141ParameterDelimiters

/-! CWE-142, Variant. The approved parser reports a value boundary
on the same changed output, with valid nonempty source and output spans. -/
namespace CWE

abbrev ValueDelimiterNeutralization
    (m : SyntaxBoundaries Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure .value input

theorem valueDelimiterNeutralization_implies_improperDelimiterNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (h : ValueDelimiterNeutralization m input) : ImproperDelimiterNeutralization m input :=
  ⟨.value, trivial, h⟩

end CWE
