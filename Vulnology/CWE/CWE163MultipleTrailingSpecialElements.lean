import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE162TrailingSpecialElements

/-! CWE-163, Variant. Actual upstream trailing special elements
are not neutralized for the same downstream interpretation. Count and original
location do not substitute for an actual origin-to-effect trace. -/
namespace CWE

abbrev MultipleTrailingSpecialElementNeutralization (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure m.Trailing 2 input

theorem multipleTrailingSpecialElements_imply_single
    {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : MultipleTrailingSpecialElementNeutralization m input) : TrailingSpecialElementNeutralization m input :=
  positionedSpecialElementsFailure_weaken_minimum (by decide) h

end CWE
