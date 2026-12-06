import VulnologyTests.Assert
import VulnologyExamples.ResourceClearingExamples

namespace VulnologyTests.Rejections.ResourceClearingExamples

-- resource-clearing-overclaim-free-is-realloc-244
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveHeapBufferReallocation (reallocationModel secure referencePolicy freeCommands) 1
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by simp only [ordinary_free_is_226_but_not_244.2 1]

-- resource-clearing-overclaim-in-place-is-reuse-226
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveInformationNotClearedBeforeReuse (clearingModel inPlace referencePolicy inPlaceCommands) 3
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by simp only [reserved_in_place_is_not_reuse_226 3]

-- resource-clearing-overclaim-failed-realloc-is-release
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveInformationNotClearedBeforeReuse (clearingModel moving referencePolicy failedCommands) 3
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by simp only [failed_allocator_is_not_a_release_226 3]

-- resource-clearing-overclaim-manual-is-realloc
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveHeapBufferReallocation (reallocationModel secure referencePolicy moveCommands) 1
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by simp only [manual_move_is_not_realloc_244 1]

-- resource-clearing-overclaim-all-partial-clears-unsafe
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in SensitiveInformationNotClearedBeforeReuse (clearingModel twoCellProgram referencePolicy moveCommands) 3
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by simp only [partial_clear_can_remove_every_sensitive_value 3]

-- resource-clearing-overclaim-metadata-clears-storage
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in wordsAt (execution {secure with clear := .pointerOnly} referencePolicy [secret,.clear 1]).state 0 = some [0,0,0]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by rfl

-- resource-clearing-overclaim-new-block-clear-clears-old
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in wordsAt (execution moving referencePolicy (moveCommands ++ [.clear 1])).state 0 = some [0,0,0]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by rfl

-- resource-clearing-overclaim-clear-before-copy-preserves-data
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in readValues (execution {secure with resize := .clearThenCopy} referencePolicy readCommands).state = [7,8,9]
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by rfl

-- resource-clearing-overclaim-unknown-sensitivity-public
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in sensitivity {referencePolicy with sensitivity := none} 7 = .ok false
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by rfl

-- resource-clearing-overclaim-unknown-identity-actual-call
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in (calls (execution moving {referencePolicy with pool := none} moveCommands).state).length = 1
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by rfl

-- resource-clearing-overclaim-unknown-clear-erases-partial
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in (execution {secure with clear := .unknown} referencePolicy moveCommands).state.heap.resources.length = 1
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by rfl

-- resource-clearing-overclaim-oversized-clear-clamps
expect_proof_error
example : (
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in (execution {secure with clear := .firstCells 4} referencePolicy [secret,.clear 1]).error = none
) :=
open CWE CWE.ResourceClearingRuntime CWE.ResourceClearingExamples in by rfl

end VulnologyTests.Rejections.ResourceClearingExamples
