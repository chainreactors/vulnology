import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE160LeadingSpecialElements

/-! CWE-161, Variant. Actual upstream leading special elements
are not neutralized for the same downstream interpretation. Count and original
location do not substitute for an actual origin-to-effect trace. -/
namespace CWE

abbrev MultipleLeadingSpecialElementNeutralization (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure m.Leading 2 input

theorem multipleLeadingSpecialElements_imply_single
    {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : MultipleLeadingSpecialElementNeutralization m input) : LeadingSpecialElementNeutralization m input :=
  positionedSpecialElementsFailure_weaken_minimum (by decide) h

end CWE
