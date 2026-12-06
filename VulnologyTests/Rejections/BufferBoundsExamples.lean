import VulnologyTests.Assert
import VulnologyExamples.BufferBoundsExamples

namespace VulnologyTests.Rejections.BufferBoundsExamples

-- buffer-read-is-write-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples in OutOfBoundsWrite (raw extents) ⟨0,4,false⟩
) :=
CWE.BufferExamples.stack_lifts_to_write

-- buffer-negative-is-past-end-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples in StackBufferOverflow allocations ⟨0,-1,true⟩
) :=
CWE.BufferExamples.stack_past_end

-- buffer-storage-tag-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples in StackBufferOverflow allocations ⟨1,8,true⟩
) :=
CWE.BufferExamples.stack_past_end

-- buffer-stack-is-heap-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples in HeapBufferOverflow allocations ⟨0,4,true⟩
) :=
CWE.BufferExamples.heap_past_end

-- buffer-raw-is-guarded-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples in ∀ extents request, ¬ ImproperBufferBounds (raw extents) request
) :=
CWE.BufferExamples.guarded_all_buffers_safe

-- buffer-empty-safe-overclaim
expect_proof_error
example : (
open CWE CWE.BufferExamples in ¬ OutOfBoundsRead (raw (fun _ => 0)) ⟨0,0,false⟩
) :=
CWE.BufferExamples.read_is_not_write

end VulnologyTests.Rejections.BufferBoundsExamples
