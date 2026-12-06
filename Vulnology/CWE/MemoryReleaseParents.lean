import Vulnology.CWE.ResourceReleaseRules
import Vulnology.CWE.ResourceTrace

namespace CWE

theorem missingMemoryRelease_implies_772 {m : MemoryManagement A T Addr} {a t}
    (missing : MissingMemoryRelease m a t) : MissingResourceRelease m.release a t := missing.1

theorem missingMemoryRelease_implies_404 {m : MemoryManagement A T Addr} {a t}
    (missing : MissingMemoryRelease m a t) : ImproperResourceRelease m.release a t :=
  missingResourceRelease_implies_improperResourceRelease (missingMemoryRelease_implies_772 missing)

/-- If the allocator can reuse this memory at the observation, the additional
condition of 401 fails, even with an independently proven overdue release. -/
theorem reusable_excludes_missingMemoryRelease {m : MemoryManagement A T Addr} {a t}
    (available : m.availableForReuse a t) : ¬ MissingMemoryRelease m a t :=
  fun missing => missing.2.2 available

open scoped ResourceTrace in
theorem missing_handle_without_memory :
    ∃ (m : MemoryManagement Nat (Fin 3) Nat) (a : Nat) (t : Fin 3),
      MissingResourceRelease m.release a t ∧ ImproperResourceRelease m.release a t ∧
      ¬ MissingMemoryRelease m a t := by
  let log : List ResourceTrace.Record := [.openHandle 0, .endLifetime 0, .observe]
  let r : ResourceRelease Nat (Fin 3) := ⟨ResourceTrace.history log, fun _ _ => True, fun _ _ => True⟩
  let m : MemoryManagement Nat (Fin 3) Nat := ResourceTrace.memoryManagement log r (fun _ _ => False)
  let t : Fin 3 := ⟨2, by decide⟩
  have missing : MissingResourceRelease r 0 t := by
    dsimp [MissingResourceRelease, ResourceHistory.AtOrBefore, r, t, ResourceTrace.history, log]
    decide
  refine ⟨m, 0, t, missing, missingResourceRelease_implies_improperResourceRelease missing, ?_⟩
  rintro ⟨_, ⟨moment, addr, _, alloc⟩, _⟩
  have noAllocation : ∀ i : Fin 3, ResourceTrace.recordAt log i ≠ .allocate 0 addr := by
    simp [Fin.forall_fin_succ, Fin.succ, ResourceTrace.recordAt, log]
  exact noAllocation moment alloc

end CWE
