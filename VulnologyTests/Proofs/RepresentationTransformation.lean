import Vulnology.Mod.RepresentationTransformation

namespace VulnologyTests.Proofs.RepresentationTransformation

theorem representation_general_preservation : (
∀ (R S T M : Type) (t : CWE.RepresentationTransformation R S T M), (∀ request, t.transformation.inScope request → t.transformation.Applied request → t.Equivalent request) → ∀ request, ¬ CWE.NonEquivalentTransformation t request
) :=
by intro R S T M t preserves request; exact CWE.meaningPreservation_excludes_nonEquivalentTransformation preserves request

theorem representation_coding_attribution : (
∀ (R S T M : Type) (t : CWE.CodingTransformation R S T M) request, CWE.ImproperEncodingOrDecoding t request → CWE.NonEquivalentTransformation t.representation request
) :=
by intro R S T M t request defect; exact CWE.improperCoding_implies_nonEquivalentTransformation defect

end VulnologyTests.Proofs.RepresentationTransformation
