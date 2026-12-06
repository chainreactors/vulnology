import VulnologyTests.Assert
import Vulnology.Mod.ResourceLifetime

namespace VulnologyTests.Rejections.ResourceLifetime

-- resource-guarded-violation-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in ImproperResourceControl guarded initial
) :=
CWE.ResourceExamples.unguarded_loses_control

-- resource-unguarded-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in ¬ ImproperResourceControl unguarded initial
) :=
CWE.ResourceExamples.guarded_all_histories_safe

-- resource-late-release-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in MissingResourceRelease (release lateCleanup) 0 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.later_release_does_not_fix_earlier_observation.1

-- resource-grace-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in MissingResourceRelease { release leak with releaseDue := fun _ _ => False } 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.resource_not_released

-- resource-handle-kind-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in MissingHandleRelease (handles leak) 0 ⟨2, by decide⟩
) :=
CWE.ResourceExamples.handle_not_released

-- resource-invalidation-use-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in OperationAfterRelease (history expired) 0 ⟨1, by decide⟩
) :=
CWE.ResourceExamples.expiration_without_free

-- resource-free-dereference-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in ExpiredPointerDereference (pointers stale) 0 ⟨1, by decide⟩
) :=
CWE.ResourceExamples.stale_pointer_is_dereferenced

-- resource-cleaned-memory-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in MissingMemoryRelease (memory lateCleanup) 0 ⟨3, by decide⟩
) :=
CWE.ResourceExamples.memory_not_reusable

-- resource-address-reuse-overclaim
expect_proof_error
example : (
open CWE CWE.ResourceExamples in DoubleFree (memory reused) 1 ⟨3, by decide⟩
) :=
by
  refine ⟨trivial, ⟨0, by decide⟩, ⟨1, by decide⟩, 4096, 4096, rfl, by decide, ⟨true, true, rfl⟩, by decide, ⟨true, true, rfl⟩⟩

end VulnologyTests.Rejections.ResourceLifetime
