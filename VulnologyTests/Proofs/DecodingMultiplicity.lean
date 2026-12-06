import Vulnology.CWE.DecodingMultiplicity

namespace VulnologyTests.Proofs.DecodingMultiplicity

theorem case_174_to_675_once_only_applies_to_the_decoded_origin_layer_and_scheme : (
open CWE in ∀ {T D L S V : Type} {m : DecodingOccurrences T D L S V} {origin : D} {onceOnly : D → L × S → Prop},
  DoubleDecodingOfSameData m origin →
  (∀ event, m.decoding.inScope event → m.decoding.Applied event → m.origin event = origin →
    onceOnly origin (m.layer event, m.scheme event)) →
  ∃ operation event, MultipleOperationsInSingleOperationContext (m.operations onceOnly) origin operation event
) :=
open CWE in fun repeated required => DecodingOccurrences.doubleDecoding_violates_onceOnly repeated required

end VulnologyTests.Proofs.DecodingMultiplicity
