import Vulnology.CWE.ResourceLifetime
import Vulnology.CWE.CWE775HandleLeak

/-! CWE-415, Variant. Two ordered free calls refer to the same address and
allocation lifetime. Reallocating at that address creates a distinct lifetime. -/
namespace CWE

abbrev DoubleFree (m : MemoryManagement Allocation Moment Address)
    (allocation : Allocation) (second : Moment) : Prop :=
  m.release.history.inScope allocation second ∧ ∃ acquired first base address,
    m.allocates allocation acquired base ∧ m.release.history.before acquired first ∧
    m.freeCall allocation first address ∧ m.release.history.before first second ∧
    m.freeCall allocation second address

end CWE
