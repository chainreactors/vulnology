import Vulnology.Mod.RepresentationTransformation
import Vulnology.CWE.MessageFlowModel

namespace CWE.CodingTransformation

theorem changedMeaning_violatesMessageContract
    {coding : CodingTransformation Request Source Wire Meaning} {flow : MessageFlow Request Wire Meaning}
    {request : Request} {expected parsed : Meaning}
    (wrong : ImproperEncodingOrDecoding coding request)
    (source : ∀ meaning, coding.representation.sourceMeaning request
      (coding.representation.transformation.input request) meaning ↔ meaning = expected)
    (target : ∀ meaning, coding.representation.targetMeaning request
      (coding.representation.transformation.output request) meaning ↔ meaning = parsed)
    (scope : flow.inScope request)
    (sent : flow.produced request (coding.representation.transformation.output request))
    (interpreted : flow.interpret (coding.representation.transformation.output request) (some parsed))
    (contract : ∀ meaning, flow.acceptable request meaning → meaning = expected) :
    ImproperNeutralization flow request := by
  refine ⟨scope, _, some parsed, sent, interpreted, ?_⟩
  intro safe
  have same : parsed = expected := contract parsed safe
  apply wrong.2.2
  intro meaning
  rw [source meaning, target meaning, same]

end CWE.CodingTransformation
