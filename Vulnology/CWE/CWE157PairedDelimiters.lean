import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.TokenSpan
import Vulnology.CWE.PairedDelimiters

/-! CWE-157, Variant. Actual begin/end group syntax that should be neutralized
changes interpretation. Proper pairing and syntax validity alone are not safety;
unmatched ends can also change interpretation, including parse failure. -/
namespace CWE

abbrev PairedDelimiterNeutralization
    (m : PairedDelimiters Input Wire Meaning Token) (input : Input) : Prop :=
  m.observed.Failure m.Defect input

theorem pairedDelimiterNeutralization_implies_improperSpecialElementNeutralization
    {m : PairedDelimiters Input Wire Meaning Token} {input}
    (h : PairedDelimiterNeutralization m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
