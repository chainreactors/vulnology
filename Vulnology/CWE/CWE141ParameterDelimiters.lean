import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE140Delimiters

/-! CWE-141, Variant. The approved parser reports a parameter boundary
on the same changed output, with valid nonempty source and output spans. -/
namespace CWE

abbrev ParameterDelimiterNeutralization
    (m : SyntaxBoundaries Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure .parameter input

theorem parameterDelimiterNeutralization_implies_improperDelimiterNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (h : ParameterDelimiterNeutralization m input) : ImproperDelimiterNeutralization m input :=
  ⟨.parameter, trivial, h⟩

end CWE
