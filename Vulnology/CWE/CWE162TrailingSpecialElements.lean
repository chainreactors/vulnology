import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE161MultipleLeadingSpecialElements

/-! CWE-162, Variant. Actual upstream trailing special elements
are not neutralized for the same downstream interpretation. Count and original
location do not substitute for an actual origin-to-effect trace. -/
namespace CWE

abbrev TrailingSpecialElementNeutralization (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure m.Trailing 1 input

theorem trailingSpecialElements_imply_improperSpecialElementNeutralization
    {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : TrailingSpecialElementNeutralization m input) : ImproperSpecialElementNeutralization m.elements input :=
  positionedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
