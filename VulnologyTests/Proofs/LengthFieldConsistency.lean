import Vulnology.CWE.LengthFieldConsistency

namespace VulnologyTests.Proofs.LengthFieldConsistency

theorem case_130_structural_parent : (
open CWE in ∀ {I W V : Type} {m : HandlingObservation I W V ParsedLength} {i : I}, ImproperLengthParameterHandling m i → (∀ w v p, m.observes i w v p → p.Mismatch → p.field ≠ p.payload) → ImproperInconsistentStructuralElementHandling (ParsedLength.consistency m) i
) :=
@CWE.ParsedLength.distinct_mismatch_violates_consistency

end VulnologyTests.Proofs.LengthFieldConsistency
