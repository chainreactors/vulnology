import Vulnology.CWE.DataManagerEncapsulation

namespace VulnologyTests.Proofs.DataManagerEncapsulation

theorem case_1083_to_1061_bypass_discloses_internal_detail : (
open CWE CWE.Encapsulation in ∀ {S C D M : Type} (r : DataManagerRouting.Routes S C)
    (reveal : S × List C → Option (Detail D M)) (client : S × List C → C) (policy : Detail D M → C → Prop),
  (∀ access ∈ r.accesses, r.expected ∉ access.2 → ∃ detail, reveal access = some detail ∧ policy detail (client access)) →
  DataAccessOutsideExpectedManager r → InsufficientEncapsulation (Boundary.observed r.accesses reveal client policy)
) :=
fun r reveal client policy identified bypass => CWE.DataManagerRouting.bypass_exposes_detail identified bypass

theorem case_1057_to_1061_bypass_discloses_internal_detail : (
open CWE CWE.Encapsulation in ∀ {S C D M : Type} (r : DataManagerRouting.Routes S C) (deployment : DataManagerRouting.Deployment C)
    (reveal : S × List C → Option (Detail D M)) (client : S × List C → C) (policy : Detail D M → C → Prop),
  (∀ access ∈ r.accesses, r.expected ∉ access.2 → ∃ detail, reveal access = some detail ∧ policy detail (client access)) →
  DataAccessOutsideDedicatedCentralManager r deployment → InsufficientEncapsulation (Boundary.observed r.accesses reveal client policy)
) :=
fun r deployment reveal client policy identified bypass => CWE.DataManagerRouting.bypass_exposes_detail identified (CWE.dedicatedCentralAccess_implies_expectedManager bypass)

end VulnologyTests.Proofs.DataManagerEncapsulation
