import Vulnology.CWE.ThreadedStorageSynchronization

namespace VulnologyTests.Proofs.ThreadedStorageSynchronization

theorem case_1058_parent_reachable_conflict : (
open CWE in ∀ (m : CallableStorage Nat Nat) owner slot (p : SynchronizationProtocol Nat Nat Nat Nat) initial, UnsafeNonfinalStorableInMultithreadedCallable m owner slot → p.inScope slot → p.shared slot → p.requiresExclusive slot → (m.unsafeUse owner slot → ∃ events state first second, TransitionSystem.Runs p.step initial events state ∧ p.overlaps state slot first second ∧ first ≠ second) → ImproperSynchronization p initial
) :=
CWE.CallableStorage.implies_synchronization

end VulnologyTests.Proofs.ThreadedStorageSynchronization
