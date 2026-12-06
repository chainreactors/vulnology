import Vulnology.CWE.CWE1058ThreadedStorage

namespace VulnologyTests.Proofs.CWE1058ThreadedStorage

theorem case_1058_member : (
open CWE in let m : CallableStorage Nat Nat := ⟨fun _ => True, fun fn slot => fn = 1 ∧ slot = 2, fun _ => .member, fun _ => false, fun _ _ => True⟩; UnsafeNonfinalStorableInMultithreadedCallable m 1 2
) :=
by decide

theorem case_1058_static : (
open CWE in let m : CallableStorage Nat Nat := ⟨fun _ => True, fun fn slot => fn = 1 ∧ slot = 2, fun _ => .staticStorable, fun _ => false, fun _ _ => True⟩; UnsafeNonfinalStorableInMultithreadedCallable m 1 2
) :=
by decide

theorem case_1058_other_owner : (
open CWE in let m : CallableStorage Nat Nat := ⟨fun _ => True, fun fn slot => fn = 1 ∧ slot = 2, fun _ => .member, fun _ => false, fun _ _ => True⟩; ¬ UnsafeNonfinalStorableInMultithreadedCallable m 0 2
) :=
by decide

theorem case_1058_unrelated_storage : (
open CWE in let m : CallableStorage Nat Nat := ⟨fun _ => True, fun fn slot => fn = 1 ∧ slot = 2, fun _ => .other, fun _ => false, fun _ _ => True⟩; ¬ UnsafeNonfinalStorableInMultithreadedCallable m 1 2
) :=
by decide

theorem case_1058_final_binding : (
open CWE in ∀ (m : CallableStorage Nat Nat) owner slot, m.isFinal slot = true → ¬ UnsafeNonfinalStorableInMultithreadedCallable m owner slot
) :=
fun _ _ _ final bad => Bool.noConfusion (final.symm.trans bad.2.2.2.1)

end VulnologyTests.Proofs.CWE1058ThreadedStorage
