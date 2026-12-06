import Vulnology.CWE.SignalCallOverlap

namespace VulnologyTests.Proofs.SignalCallOverlap

theorem case_479_driver_overlap_iff_unguarded : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ∀ {S : Type} (program : Program) (annotations : SignalHandlerCode Unit S Nat Function), SignalHandlerNonReentrantCall (handlerBody program caller annotations) () ∧ (ConcurrentNonReentrantCall (concurrent program) start ↔ program.guarded = false)
) :=
@CWE.ReentrantCallExamples.driver_call_overlap_iff

theorem case_479_guarded_handler_call_without_overlap : (
open CWE CWE.ReentrantCallRuntime CWE.ReentrantCallInterpretation CWE.ReentrantCallExamples in ∀ {S : Type} (annotations : SignalHandlerCode Unit S Nat Function), SignalHandlerNonReentrantCall (handlerBody guarded caller annotations) () ∧ ¬ ConcurrentNonReentrantCall (concurrent guarded) start
) :=
@CWE.ReentrantCallExamples.guarded_driver_call_without_overlap

end VulnologyTests.Proofs.SignalCallOverlap
