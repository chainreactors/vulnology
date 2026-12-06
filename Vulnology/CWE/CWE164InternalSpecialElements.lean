import Vulnology.CWE.NeutralizationExamples
import Vulnology.CWE.CWE163MultipleTrailingSpecialElements

/-! CWE-164, Variant. Actual upstream internal special elements
are not neutralized for the same downstream interpretation. Count and original
location do not substitute for an actual origin-to-effect trace. -/
namespace CWE

abbrev InternalSpecialElementNeutralization (m : PositionedSpecialElements Input Wire Meaning Token) (input : Input) : Prop :=
  m.Failure m.Internal 1 input

theorem internalSpecialElements_imply_improperSpecialElementNeutralization
    {m : PositionedSpecialElements Input Wire Meaning Token} {input : Input}
    (h : InternalSpecialElementNeutralization m input) : ImproperSpecialElementNeutralization m.elements input :=
  positionedSpecialElementsFailure_implies_improperSpecialElementNeutralization h

end CWE
