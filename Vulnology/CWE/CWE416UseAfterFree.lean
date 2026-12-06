import Vulnology.CWE.CWE664ResourceControl
import Vulnology.CWE.ResourceReleaseRules
import Vulnology.CWE.CWE672OperationAfterRelease
import Vulnology.CWE.ResourceTrace
import Vulnology.Mod.PointerHistory

/-! CWE-416, Variant. Reference/use of the old allocation follows its completed
free. It remains invalid even if its address is reused by a new allocation. -/
namespace CWE

abbrev UseAfterFree (m : MemoryManagement Allocation Moment Address)
    (allocation : Allocation) (current : Moment) : Prop :=
  m.release.history.inScope allocation current ∧ ∃ acquired freed base address,
    m.allocates allocation acquired base ∧ m.release.history.before acquired freed ∧
    m.release.history.released allocation freed ∧
    m.release.history.before freed current ∧ m.references allocation current address

theorem useAfterFree_with_operation_binding_implies_operationAfterRelease
    {m : MemoryManagement Allocation Moment Address} {allocation : Allocation} {current : Moment}
    (h : UseAfterFree m allocation current)
    (binding : ∀ address, m.references allocation current address →
      m.release.history.operates allocation current) :
    OperationAfterRelease m.release.history allocation current := by
  rcases h.2 with ⟨_, freed, _, address, _, _, released, prior, used⟩
  exact ⟨h.1, binding address used, freed, prior, Or.inl released⟩

end CWE
