import VulnologyExamples.BufferBoundsExamples

namespace VulnologyTests.Proofs.BufferBoundsExamples

theorem buffer_past_end_read : (
open CWE CWE.BufferExamples in BufferOverread (raw extents) ⟨0,4,false⟩
) :=
CWE.BufferExamples.past_end_read

theorem buffer_before_start_read : (
open CWE CWE.BufferExamples in BufferUnderread (raw extents) ⟨0,-1,false⟩
) :=
CWE.BufferExamples.before_start_read

theorem buffer_before_start_write : (
open CWE CWE.BufferExamples in BufferUnderwrite (raw extents) ⟨0,-1,true⟩
) :=
CWE.BufferExamples.before_start_write

theorem buffer_stack_overflow : (
open CWE CWE.BufferExamples in StackBufferOverflow allocations ⟨0,4,true⟩
) :=
CWE.BufferExamples.stack_past_end

theorem buffer_heap_overflow : (
open CWE CWE.BufferExamples in HeapBufferOverflow allocations ⟨1,8,true⟩
) :=
CWE.BufferExamples.heap_past_end

theorem buffer_read_attribution : (
open CWE CWE.BufferExamples in ImproperBufferBounds (raw extents) ⟨0,4,false⟩
) :=
CWE.BufferExamples.read_lifts_to_bounds

theorem buffer_write_attribution : (
open CWE CWE.BufferExamples in OutOfBoundsWrite (raw extents) ⟨0,4,true⟩
) :=
CWE.BufferExamples.stack_lifts_to_write

theorem buffer_underwrite_not_past_end : (
open CWE CWE.BufferExamples in BufferUnderwrite (raw extents) ⟨0,-1,true⟩ ∧ ¬ StackBufferOverflow allocations ⟨0,-1,true⟩
) :=
CWE.BufferExamples.underwrite_is_not_past_end

theorem buffer_storage_same_target : (
open CWE CWE.BufferExamples in HeapBufferOverflow allocations ⟨1,8,true⟩ ∧ ¬ StackBufferOverflow allocations ⟨1,8,true⟩
) :=
CWE.BufferExamples.other_stack_buffer_does_not_classify_heap_write

theorem buffer_stack_not_heap : (
open CWE CWE.BufferExamples in ¬ HeapBufferOverflow allocations ⟨0,4,true⟩
) :=
CWE.BufferExamples.stack_write_is_not_heap_write

theorem buffer_empty : (
open CWE CWE.BufferExamples in OutOfBoundsRead (raw (fun _ => 0)) ⟨0,0,false⟩
) :=
CWE.BufferExamples.empty_buffer_has_no_position

theorem buffer_address_only : (
open CWE CWE.BufferExamples in ∀ extents request, ¬ ImproperBufferBounds (addressOnly extents) request
) :=
CWE.BufferExamples.address_formation_is_not_an_access

theorem buffer_wrong_check_context : (
open CWE CWE.BufferExamples in OutOfBoundsRead wrongBufferCheck ⟨0,4,false⟩
) :=
CWE.BufferExamples.checking_another_buffer_is_not_sufficient

theorem buffer_read_not_write : (
open CWE CWE.BufferExamples in ¬ OutOfBoundsWrite (raw extents) ⟨0,4,false⟩
) :=
CWE.BufferExamples.read_is_not_write

theorem buffer_guarded_all_inputs : (
open CWE CWE.BufferExamples in ∀ extents request, ¬ ImproperBufferBounds (guarded extents) request
) :=
CWE.BufferExamples.guarded_all_buffers_safe

end VulnologyTests.Proofs.BufferBoundsExamples
