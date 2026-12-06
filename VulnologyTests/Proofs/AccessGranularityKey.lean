import Vulnology.CWE.AccessGranularityKey

namespace VulnologyTests.Proofs.AccessGranularityKey

theorem case_1220_keyed_pair_iff : (
open CWE in ∀ {R K : Type} (key : R → K) (grant restrict : R) (table : Option (K → Prop)) (required protects : Prop), InsufficientAccessControlGranularity (keyedAccessPair key grant restrict table required protects) (AccessDistinction.pair grant restrict) ↔ table.isSome = true ∧ required ∧ protects ∧ grant ≠ restrict ∧ key grant = key restrict
) :=
@CWE.keyed_access_pair_iff

end VulnologyTests.Proofs.AccessGranularityKey
