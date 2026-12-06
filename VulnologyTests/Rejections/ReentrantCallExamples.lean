import VulnologyTests.Assert
import VulnologyExamples.ReentrantCallExamples

namespace VulnologyTests.Rejections.ReentrantCallExamples

-- reentrant-call-guarded-overlap-overclaim
expect_proof_error
example : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ConcurrentNonReentrantCall (concurrent guarded) start
) :=
by exact CWE.ReentrantCallExamples.concurrent_same_function_needs_no_damage

-- reentrant-call-missing-belief-overclaim
expect_proof_error
example : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in UnintendedNestedNonReentrantInvocation (nested {unchecked with believesReentrant := false}) start
) :=
by exact CWE.ReentrantCallExamples.different_method_entry_effect_is_nested

end VulnologyTests.Rejections.ReentrantCallExamples
