import Vulnology.CWE.CWE1058ThreadedStorage
import Vulnology.CWE.SynchronizationModel

namespace CWE.CallableStorage

/-- Transfer to CWE-662 for the same slot if its unsafe use has a reachable
overlap violating an independently required exclusive-access contract. -/
theorem implies_synchronization (m : CallableStorage Callable Slot) (callable : Callable) (slot : Slot)
    (p : SynchronizationProtocol Machine Event Slot Actor) (initial : Machine)
    (bad : UnsafeNonfinalStorableInMultithreadedCallable m callable slot)
    (scope : p.inScope slot) (shared : p.shared slot) (exclusive : p.requiresExclusive slot)
    (reachable : m.unsafeUse callable slot → ∃ events state first second,
      TransitionSystem.Runs p.step initial events state ∧ p.overlaps state slot first second ∧ first ≠ second) :
    ImproperSynchronization p initial := by
  obtain ⟨events, state, first, second, run, overlap, diff⟩ := reachable bad.2.2.2.2
  exact ⟨events, state, run, fun safe => diff (safe slot scope shared exclusive first second overlap)⟩

end CWE.CallableStorage
