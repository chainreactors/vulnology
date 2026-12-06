import Vulnology.CWE.GuardedAllocationSource

namespace VulnologyTests.Proofs.GuardedAllocationSource

theorem allocation_source_all_requests : (
open CWE CWE.GuardedAllocation in ∀ (r : C.Rule) (e : r.Facts), r.Certified e
) :=
CWE.GuardedAllocation.C.Rule.certificate

theorem allocation_source_store_control : (
open CWE CWE.GuardedAllocation in ∀ (r : C.Rule) (e : r.Facts) (q : Request), r.writes e q = true ↔ r.write e q
) :=
CWE.GuardedAllocation.C.Rule.writes_iff

end VulnologyTests.Proofs.GuardedAllocationSource
