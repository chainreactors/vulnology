import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.CWE772MissingResourceRelease

/-! CWE-401, Variant. Allocated memory is not released after use and remains
unavailable for reallocation/reuse. A release obligation alone is insufficient. -/
namespace CWE

abbrev MissingMemoryRelease (m : MemoryManagement Allocation Moment Address)
    (allocation : Allocation) (observed : Moment) : Prop :=
  MissingResourceRelease m.release allocation observed ∧
    (∃ acquired address, m.release.history.AtOrBefore acquired observed ∧
      m.allocates allocation acquired address) ∧ ¬ m.availableForReuse allocation observed

end CWE
