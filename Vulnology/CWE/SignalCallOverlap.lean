import Vulnology.CWE.CWE479SignalNonReentrantCall
import Vulnology.Mod.ReentrantCallRuntime
import VulnologyExamples.ReentrantCallExamples

namespace CWE.ReentrantCallExamples

open ReentrantCallRuntime ReentrantCallInterpretation

/-- The host designates one entry as its signal handler. Bind its call sites to
the executable body at the same PC. Signal associations, sequence annotations
and repeatability remain independent inputs of the host's code interpretation. -/
def handlerBody (program : Program) (entryFrame : Invocation)
    (annotations : SignalHandlerCode Unit Signal Nat Function) : SignalHandlerCode Unit Signal Nat Function :=
  { annotations with
    inScope := fun _ => True
    defined := fun _ => (instruction program entryFrame 0).isSome = true
    contains := fun _ pc => (instruction program entryFrame pc).isSome = true
    calls := fun pc callee => ∃ resource,
      instruction program entryFrame pc = some (.invoke (some callee) resource)
    nonReentrantFunction := fun callee => nonReentrant callee = true }

theorem driver_calls_sensitive (program : Program) (annotations : SignalHandlerCode Unit Signal Nat Function) :
    SignalHandlerNonReentrantCall (handlerBody program caller annotations) () :=
  ⟨trivial, rfl, 0, .sensitive, rfl, ⟨some .primary, rfl⟩, rfl⟩

/-- The two scheduled drivers share one resource. Their first instructions are
independent of the later call route, belief and preservation policies. -/
theorem driver_call_overlap_iff (program : Program) (annotations : SignalHandlerCode Unit Signal Nat Function) :
    SignalHandlerNonReentrantCall (handlerBody program caller annotations) () ∧
    (ConcurrentNonReentrantCall (concurrent program) start ↔ program.guarded = false) := by
  refine ⟨driver_calls_sensitive program annotations, ?_, unguarded_drivers_overlap program⟩
  intro overlap
  cases guard : program.guarded with
  | false => rfl
  | true => exact (guarded_excludes_concurrent program start guard overlap).elim

theorem guarded_driver_call_without_overlap (annotations : SignalHandlerCode Unit Signal Nat Function) :
    SignalHandlerNonReentrantCall (handlerBody guarded caller annotations) () ∧
    ¬ ConcurrentNonReentrantCall (concurrent guarded) start :=
  ⟨driver_calls_sensitive guarded annotations, guarded_excludes_concurrent guarded start rfl⟩

end CWE.ReentrantCallExamples
