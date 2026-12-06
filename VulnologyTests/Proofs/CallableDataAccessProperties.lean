import Vulnology.CWE.CallableDataAccessProperties

namespace VulnologyTests.Proofs.CallableDataAccessProperties

theorem callable_access_per_resource_witness : (
open CWE.CallableDataAccess in ∀ (rs : List (Resource Nat)) limit, limit < accessCount .perResource rs ↔ ∃ r ∈ rs, limit < rs.count r
) :=
CWE.CallableDataAccess.perResource_exceeds_iff

theorem callable_access_per_resource_bound : (
open CWE.CallableDataAccess in ∀ rs : List (Resource Nat), accessCount .perResource rs ≤ accessCount .combined rs
) :=
CWE.CallableDataAccess.perResource_le_combined

end VulnologyTests.Proofs.CallableDataAccessProperties
