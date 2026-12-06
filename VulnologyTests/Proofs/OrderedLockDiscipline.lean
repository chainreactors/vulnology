import Vulnology.CWE.OrderedLockDiscipline

namespace VulnologyTests.Proofs.OrderedLockDiscipline

theorem case_833_to_667_required_lock_progress : (
open CWE in ∀ {S E R A : Type} (progress : LockProgress S E R A) (rank : S → A → Nat) (start : S),
  Deadlock progress start → ImproperLocking (progress.orderedDiscipline rank) start
) :=
fun _ _ _ => CWE.LockProgress.deadlock_violates_order

end VulnologyTests.Proofs.OrderedLockDiscipline
