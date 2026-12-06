import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE164InternalSpecialElements

/-! CWE-165, Variant. Actual upstream internal special elements
are not neutralized for the same downstream interpretation. Count and original
location do not substitute for an actual origin-to-effect trace. -/
namespace CWE

abbrev MultipleInternalSpecialElementNeutralization (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure m.Internal 2 input

theorem multipleInternalSpecialElements_imply_single
    {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : MultipleInternalSpecialElementNeutralization m input) : InternalSpecialElementNeutralization m input :=
  positionedSpecialElementsFailure_weaken_minimum (by decide) h

end CWE
