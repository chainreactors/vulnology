import Vulnology.CWE.ExclusiveResourceLock

namespace VulnologyTests.Proofs.ExclusiveResourceLock

theorem case_413_no_lock : (
open CWE in ImproperResourceLocking (⟨1,some 2⟩ : LockOperation Nat Nat) ([] : List Nat) (fun _ _ => True) (fun r _ l => r = l)
) :=
by decide

theorem case_413_unrelated_arrangement : (
open CWE in ImproperResourceLocking (⟨1,some 2⟩ : LockOperation Nat Nat) [3] (fun _ _ => True) (fun r _ l => r = l)
) :=
by decide

theorem case_413_abandoned_use : (
open CWE in ¬ ImproperResourceLocking (⟨1,none⟩ : LockOperation Nat Nat) ([] : List Nat) (fun _ _ => True) (fun r _ l => r = l)
) :=
by decide

end VulnologyTests.Proofs.ExclusiveResourceLock
