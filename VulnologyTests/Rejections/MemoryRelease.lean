import VulnologyTests.Assert
import Vulnology.Mod.MemoryRelease

namespace VulnologyTests.Rejections.MemoryRelease

-- memory-release-guard-refusal-is-call-overclaim
expect_proof_error
example : (
(CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.environment (CWE.MemoryReleaseExamples.originState .stack) (CWE.MemoryReleaseExamples.request 10 0)).2 = .invoked CWE.MemoryReleaseExamples.stackContext.execution
) :=
by rfl

-- memory-release-returned-error-is-not-attempt-overclaim
expect_proof_error
example : (
¬ CWE.InvalidMemoryRelease CWE.MemoryReleaseExamples.errorContext.model 0 CWE.MemoryReleaseExamples.errorInvocation
) :=
CWE.MemoryReleaseProtocol.checked_context_excludes_invalidMemoryRelease CWE.MemoryReleaseExamples.errorContext 0 CWE.MemoryReleaseExamples.errorInvocation

-- memory-release-sized-arguments-do-not-matter-overclaim
expect_proof_error
example : (
¬ CWE.InvalidMemoryRelease CWE.MemoryReleaseExamples.wrongCountContext.model 0 CWE.MemoryReleaseExamples.wrongCountContext.execution
) :=
CWE.MemoryReleaseProtocol.checked_context_excludes_invalidMemoryRelease CWE.MemoryReleaseExamples.wrongCountContext 0 CWE.MemoryReleaseExamples.wrongCountContext.execution

-- memory-release-new-is-genuine-nonheap-overclaim
expect_proof_error
example : (
CWE.FreeOfNonheapMemory CWE.MemoryReleaseExamples.mismatchContext.model 0 CWE.MemoryReleaseExamples.mismatchContext.execution
) :=
CWE.MemoryReleaseExamples.stack_free_is_nonheap_call

-- memory-release-interior-is-allocator-mismatch-overclaim
expect_proof_error
example : (
CWE.MismatchedMemoryRelease CWE.MemoryReleaseExamples.interiorContext.model 0 CWE.MemoryReleaseExamples.interiorContext.execution
) :=
CWE.MemoryReleaseExamples.new_free_is_actual_allocator_mismatch

-- memory-release-null-has-fabricated-allocation-overclaim
expect_proof_error
example : (
CWE.MemoryReleaseProtocol.lookupOrigin (CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseProtocol.initial ⟨some .null, 10, none⟩).1.origins 1 = some (CWE.MemoryReleaseExamples.original .malloc)
) :=
by rfl

-- memory-release-old-origin-binds-replacement-overclaim
expect_proof_error
example : (
CWE.MemoryReleaseExamples.reusedContext.model.origin 1 0 1
) :=
by exact ⟨rfl, rfl, rfl⟩

-- memory-release-unknown-pointer-is-null-overclaim
expect_proof_error
example : (
(CWE.MemoryReleaseProtocol.release CWE.MemoryReleaseExamples.environment CWE.MemoryReleaseProtocol.initial ⟨none, 10, none⟩).2 = .invoked ⟨0, none, ⟨some .null, 10, none⟩, .noOp⟩
) :=
by rfl

-- memory-release-undefined-retains-known-heap-overclaim
expect_proof_error
example : (
(CWE.MemoryReleaseProtocol.uncheckedRelease CWE.MemoryReleaseExamples.environment (CWE.MemoryReleaseExamples.originState .stack) (CWE.MemoryReleaseExamples.request 10 0)).1.heapKnown = true
) :=
by rfl

-- memory-release-undefined-is-successful-free-overclaim
expect_proof_error
example : (
CWE.MemoryReleaseExamples.stackContext.execution.outcome = .freed
) :=
by rfl

-- memory-release-stale-pointer-borrows-new-allocator-overclaim
expect_proof_error
example : (
CWE.MismatchedMemoryRelease CWE.MemoryReleaseExamples.staleContext.model 0 CWE.MemoryReleaseExamples.staleContext.execution
) :=
CWE.MemoryReleaseExamples.new_free_is_actual_allocator_mismatch

-- memory-release-unknown-behavior-is-undefined-overclaim
expect_proof_error
example : (
(CWE.MemoryReleaseProtocol.uncheckedRelease { CWE.MemoryReleaseExamples.environment with invalidBehavior := none } (CWE.MemoryReleaseExamples.originState .stack) (CWE.MemoryReleaseExamples.request 10 0)).2 = .invoked CWE.MemoryReleaseExamples.stackContext.execution
) :=
by rfl

end VulnologyTests.Rejections.MemoryRelease
