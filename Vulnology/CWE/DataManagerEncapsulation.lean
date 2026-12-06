import Vulnology.CWE.DataManagerRouting
import Vulnology.CWE.EncapsulationObservations

namespace CWE.DataManagerRouting

open Encapsulation

theorem bypass_exposes_detail {S C D M : Type} {r : Routes S C}
    {reveal : S × List C → Option (Detail D M)} {client : S × List C → C} {policy : Detail D M → C → Prop}
    (identified : ∀ access ∈ r.accesses, r.expected ∉ access.2 →
      ∃ detail, reveal access = some detail ∧ policy detail (client access))
    (bypass : DataAccessOutsideExpectedManager r) :
    InsufficientEncapsulation (Boundary.observed r.accesses reveal client policy) := by
  obtain ⟨access, member, skipped⟩ := bypass
  obtain ⟨detail, visible, required⟩ := identified access member skipped
  exact ⟨detail, client access, required, access, member, visible, rfl⟩

end CWE.DataManagerRouting
