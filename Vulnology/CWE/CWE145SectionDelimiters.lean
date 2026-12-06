import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.CWE144LineDelimiters

/-! CWE-145, Variant. The approved parser reports a section boundary
on the same changed output, with valid nonempty source and output spans. -/
namespace CWE

abbrev SectionDelimiterNeutralization
    (m : SyntaxBoundaries Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure .section input

theorem sectionDelimiterNeutralization_implies_improperDelimiterNeutralization
    {m : SyntaxBoundaries Input Wire Meaning Token} {input}
    (h : SectionDelimiterNeutralization m input) : ImproperDelimiterNeutralization m input :=
  ⟨.section, trivial, h⟩

end CWE
