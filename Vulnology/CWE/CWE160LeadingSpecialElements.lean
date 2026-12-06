import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.PositionedSpecialElements

/-! CWE-160, Variant. Actual upstream leading special elements
are not neutralized for the same downstream interpretation. Count and original
location do not substitute for an actual origin-to-effect trace. -/
namespace CWE

abbrev LeadingSpecialElementNeutralization (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure m.Leading 1 input

theorem leadingSpecialElements_imply_improperSpecialElementNeutralization
    {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : LeadingSpecialElementNeutralization m input) : ImproperSpecialElementNeutralization m.elements input :=
  positionedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
