import Vulnology.CWE.ObservedSpecialElements
import Vulnology.CWE.TokenSpan
import Vulnology.CWE.SyntaxToken
import Vulnology.CWE.SpecialElementConsistency

/-! CWE-168, Base. A grammar-required relation between two or more actual
special elements or reserved words is inconsistent, and the same input is not
handled as intended. Merely unintended but well-formed grouping is insufficient. -/
namespace CWE

abbrev ImproperInconsistentSpecialElementHandling
    (m : SpecialElementConsistency Input Wire Meaning Token) (input : Input) : Prop :=
  m.observed.Failure m.Defect input

theorem inconsistentSpecialElementHandling_implies_improperSpecialElementNeutralization
    {m : SpecialElementConsistency Input Wire Meaning Token} {input}
    (h : ImproperInconsistentSpecialElementHandling m input) :
    ImproperSpecialElementNeutralization m.observed.elements input :=
  observedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
