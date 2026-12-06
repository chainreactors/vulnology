import Vulnology.CWE.CodingMessageBoundary

namespace VulnologyTests.Proofs.CodingMessageBoundary

theorem case_172_to_707_delivered_meaning_violates_the_receiving_contract : (
open CWE in ∀ {R S W M : Type} {coding : CodingTransformation R S W M} {flow : MessageFlow R W M} {r expected parsed},
  ImproperEncodingOrDecoding coding r →
  (∀ m, coding.representation.sourceMeaning r (coding.representation.transformation.input r) m ↔ m = expected) →
  (∀ m, coding.representation.targetMeaning r (coding.representation.transformation.output r) m ↔ m = parsed) →
  flow.inScope r → flow.produced r (coding.representation.transformation.output r) →
  flow.interpret (coding.representation.transformation.output r) (some parsed) →
  (∀ m, flow.acceptable r m → m = expected) → ImproperNeutralization flow r
) :=
open CWE in fun wrong source target scope sent interpreted contract => CodingTransformation.changedMeaning_violatesMessageContract wrong source target scope sent interpreted contract

end VulnologyTests.Proofs.CodingMessageBoundary
