import VulnologyExamples.FunctionBufferExamples

namespace VulnologyTests.Proofs.FunctionBufferExamples

theorem function_risk_bounds_repair : (
open CWE CWE.FunctionExamples CWE.FunctionBufferExamples in ∀ request, ¬ ImproperBufferBounds (accesses (execute repaired)) request
) :=
CWE.FunctionBufferExamples.repaired_all_buffers_safe

theorem function_risk_bounds_unbounded : (
open CWE CWE.FunctionExamples CWE.FunctionBufferExamples in ImproperBufferBounds (accesses (execute unchecked)) ⟨1, 1⟩
) :=
CWE.FunctionBufferExamples.unbounded_overflow

theorem function_risk_bounds_bad_limit : (
open CWE CWE.FunctionExamples CWE.FunctionBufferExamples in ImproperBufferBounds (accesses (execute badLimit)) ⟨1, 1⟩
) :=
CWE.FunctionBufferExamples.bounded_bad_limit_overflow

theorem function_risk_bounds_short : (
open CWE CWE.FunctionExamples CWE.FunctionBufferExamples in ¬ ImproperBufferBounds (accesses (execute unchecked)) ⟨4, 0⟩
) :=
CWE.FunctionBufferExamples.short_unbounded_no_overflow

end VulnologyTests.Proofs.FunctionBufferExamples
