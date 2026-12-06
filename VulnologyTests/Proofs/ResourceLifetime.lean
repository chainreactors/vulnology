import Vulnology.Mod.ResourceLifetime

namespace VulnologyTests.Proofs.ResourceLifetime

theorem resource_missing_release : (
open CWE CWE.ResourceExamples in MissingResourceRelease (release leak) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.resource_not_released

theorem resource_memory_leak : (
open CWE CWE.ResourceExamples in MissingMemoryRelease (memory leak) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.memory_not_reusable

theorem resource_handle_leak : (
open CWE CWE.ResourceExamples in MissingHandleRelease (handles handleLeak) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.handle_not_released

theorem resource_observation_boundary : (
open CWE CWE.ResourceExamples in MissingResourceRelease (release lateCleanup) 0 ⟨2, by decide⟩ ∧ ¬ MissingResourceRelease (release lateCleanup) 0 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.later_release_does_not_fix_earlier_observation

theorem resource_grace_period : (
open CWE CWE.ResourceExamples in ¬ MissingResourceRelease { release leak with releaseDue := fun _ _ => False } 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.grace_period_is_not_a_missed_deadline

theorem resource_double_free : (
open CWE CWE.ResourceExamples in DoubleFree (memory doubleFree) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.actual_double_free

theorem resource_stale_use : (
open CWE CWE.ResourceExamples in UseAfterFree (memory stale) 0 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.stale_allocation_is_used

theorem resource_stale_use_lift : (
open CWE CWE.ResourceExamples in OperationAfterRelease (history stale) 0 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.stale_use_lifts_with_binding

theorem resource_expired_pointer : (
open CWE CWE.ResourceExamples in ExpiredPointerDereference (pointers stale) 0 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.stale_pointer_is_dereferenced

theorem resource_free_not_dereference : (
open CWE CWE.ResourceExamples in ¬ ExpiredPointerDereference (pointers stale) 0 ⟨1, by decide⟩
) :=
CWE.ResourceExamples.free_is_not_a_pointer_dereference

theorem resource_revocation : (
open CWE CWE.ResourceExamples in OperationAfterRelease (history revoked) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.revocation_without_free

theorem resource_expiration : (
open CWE CWE.ResourceExamples in OperationAfterRelease (history expired) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.expiration_without_free

theorem resource_incorrect_release : (
open CWE CWE.ResourceExamples in ImproperResourceRelease (release wrongRelease) 0 ⟨3, by decide⟩ ∧ ¬ MissingResourceRelease (release wrongRelease) 0 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.completed_but_incorrect_release

theorem resource_address_reuse : (
open CWE CWE.ResourceExamples in ¬ DoubleFree (memory reused) 1 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.address_reuse_is_not_double_free

theorem resource_one_free : (
open CWE CWE.ResourceExamples in ¬ DoubleFree (memory [.allocate 0 4096, .free 0 4096 true true]) 0 ⟨1, by decide⟩
) :=
CWE.ResourceExamples.one_free_is_not_double_free

theorem resource_memory_cleanup : (
open CWE CWE.ResourceExamples in ¬ MissingMemoryRelease (memory lateCleanup) 0 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.memory_cleanup_excludes_memory_leak

theorem resource_handle_kind : (
open CWE CWE.ResourceExamples in MissingResourceRelease (release leak) 0 ⟨2, by decide⟩ ∧ ¬ MissingHandleRelease (handles leak) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.missing_resource_does_not_establish_handle_kind

theorem resource_invalidation_is_not_use : (
open CWE CWE.ResourceExamples in ¬ OperationAfterRelease (history expired) 0 ⟨1, by decide⟩
) :=
CWE.ResourceExamples.invalidation_without_operation_is_not_use

theorem resource_guarded_all_histories : (
open CWE CWE.ResourceExamples in ¬ ImproperResourceControl guarded initial
) :=
CWE.ResourceExamples.guarded_all_histories_safe

theorem resource_unguarded_control_loss : (
open CWE CWE.ResourceExamples in ImproperResourceControl unguarded initial
) :=
CWE.ResourceExamples.unguarded_loses_control

theorem resource_reused_generation : (
open CWE CWE.ResourceExamples in ¬ allowed (effect (effect (effect initial .acquire) (.release 1)) .acquire) (.use 1) ∧ allowed (effect (effect (effect initial .acquire) (.release 1)) .acquire) (.use 2)
) :=
CWE.ResourceExamples.old_generation_is_rejected_after_reuse

theorem resource_deallocation_api_independent : (
open CWE CWE.ResourceExamples in UseAfterFree (memory nonFreeDeallocation) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.deallocation_need_not_be_free_call

theorem case_415_second_release_call_does_not_dereference_the_pointer : (
open CWE CWE.ResourceExamples in
  DoubleFree (memory doubleFree) 0 ⟨2, by decide⟩ ∧ ¬ ExpiredPointerDereference (pointers doubleFree) 0 ⟨2, by decide⟩
) :=
open CWE.ResourceExamples in by
  refine ⟨actual_double_free, ?_⟩
  rintro ⟨_, ⟨addr, dereference⟩, _⟩
  cases dereference

theorem case_416_to_825_actual_dereference_of_the_retired_allocation : (
open CWE in ∀ {A T D P : Type} (m : MemoryManagement A T D) (p : PointerValidity A T P)
    (address : P → D) a current,
  m.release.history = p.history →
  (∀ earlier base addr, m.allocates a earlier base → m.references a current addr →
    ∃ ptr, p.target ptr = a ∧ address ptr = addr ∧ p.valid ptr earlier ∧ p.dereferences ptr current) →
  (∀ ptr freed, p.history.released (p.target ptr) freed → p.history.before freed current → ¬ p.valid ptr current) →
  UseAfterFree m a current → ∃ ptr, p.target ptr = a ∧ m.references a current (address ptr) ∧ ExpiredPointerDereference p ptr current
) :=
by
  intro A T D P m p address a current same bind retired
  rintro ⟨scope, earlier, freed, base, addr, alloc, first, release, second, op⟩
  obtain ⟨ptr, target, atAddress, valid, dereferenced⟩ := bind earlier base addr alloc op
  have released : m.release.history.released a freed := release
  refine ⟨ptr, target, atAddress ▸ op, p.expired_after_release ?_ dereferenced valid (same ▸ first) ?_ (same ▸ second) (retired ptr freed)⟩
  · rw [target, ← same]
    exact scope
  · rw [target, ← same]
    exact released

theorem case_416_retired_allocation_referenced_without_dereference : (
open CWE CWE.ResourceExamples in
  let records : List Record := [.allocate 0 7, .deallocate 0, .reference 0 7]
  UseAfterFree (memory records) 0 ⟨2, by decide⟩ ∧ ¬ ExpiredPointerDereference (pointers records) 0 ⟨2, by decide⟩
) :=
by
  refine ⟨⟨trivial, ⟨0, by decide⟩, ⟨1, by decide⟩, 7, 7, rfl, by decide, rfl, by decide, Or.inl rfl⟩, ?_⟩
  rintro ⟨_, ⟨addr, dereference⟩, _⟩
  cases dereference

end VulnologyTests.Proofs.ResourceLifetime
