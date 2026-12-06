import VulnologyExamples.FunctionRiskExamples
import VulnologyExamples.BufferBoundsExamples

/-! Bind the executed copy trace's write count to actual contiguous writes.
The count includes the terminating cell; merely choosing a bounded API or
omitting a call is not substituted for this actual access relationship. -/
namespace CWE.FunctionBufferExamples

open FunctionExamples

abbrev accesses (run : Request → Option Trace) : BufferAccess Request Usage where
  inScope := fun _ => True
  extent := Usage.capacity
  reads := fun _ _ _ => False
  writes := fun request usage offset => ∃ trace,
    run request = some trace ∧ trace.usage = usage ∧ 0 ≤ offset ∧ offset < (trace.outcome : Int)

theorem bounded_trace_excludes_buffer_violation {run request}
    (safe : ∀ trace, run request = some trace → trace.outcome ≤ trace.usage.capacity) :
    ¬ ImproperBufferBounds (accesses run) request := by
  rintro ⟨_, usage, offset, read | write, invalid⟩
  · exact read
  · rcases write with ⟨trace, produced, rfl, nonnegative, beforeEnd⟩
    have bounded := safe trace produced
    apply invalid
    change 0 ≤ offset ∧ offset < (trace.usage.capacity : Int)
    exact ⟨nonnegative, by omega⟩

theorem repaired_trace_bound {request : Request} {trace : Trace}
    (produced : execute repaired request = some trace) : trace.outcome ≤ trace.usage.capacity := by
  rcases trace with ⟨function, usage, environment, outcome⟩
  have invoked : (calls repaired).invokes request function usage environment outcome := produced
  rcases invocation_iff.mp invoked with ⟨selected, rfl, rfl⟩
  rcases repaired_selects_bounded selected with ⟨positive, same⟩
  cases same
  have limit : request.capacity - 1 < request.capacity := by omega
  exact (bounded_safe_use limit).2.2 _ _ trivial rfl

theorem repaired_all_buffers_safe (request : Request) :
    ¬ ImproperBufferBounds (accesses (execute repaired)) request :=
  bounded_trace_excludes_buffer_violation (fun _ produced => repaired_trace_bound produced)

theorem unbounded_overflow : ImproperBufferBounds (accesses (execute unchecked)) ⟨1, 1⟩ := by
  refine ⟨trivial, ⟨1, 0⟩, 1, Or.inr ⟨⟨.unbounded, ⟨1, 0⟩, 1, 2⟩, rfl, rfl, by decide, by decide⟩, ?_⟩
  change ¬ (0 ≤ (1 : Int) ∧ 1 < (1 : Int))
  decide

theorem bounded_bad_limit_overflow : ImproperBufferBounds (accesses (execute badLimit)) ⟨1, 1⟩ := by
  refine ⟨trivial, ⟨1, 1⟩, 1, Or.inr ⟨⟨.bounded, ⟨1, 1⟩, 1, 2⟩, rfl, rfl, by decide, by decide⟩, ?_⟩
  change ¬ (0 ≤ (1 : Int) ∧ 1 < (1 : Int))
  decide

theorem short_unbounded_no_overflow : ¬ ImproperBufferBounds (accesses (execute unchecked)) ⟨4, 0⟩ := by
  apply bounded_trace_excludes_buffer_violation
  intro trace produced
  have actual : (⟨.unbounded, ⟨4, 0⟩, 0, 1⟩ : Trace) = trace := Option.some.inj produced
  subst trace
  decide

end CWE.FunctionBufferExamples
