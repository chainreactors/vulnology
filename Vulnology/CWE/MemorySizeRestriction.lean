import Vulnology.CWE.ExcessiveMemorySize
import Vulnology.CWE.ResourceAllocationModel

namespace CWE.MemorySizeInput

variable {m : MemorySizeInput C A B} {call : C} {resource : B} {bound : Nat}
variable {p : AllocationRestriction S E B A Site D V}

/-- Relate the same completed allocation to a reachable parent event and
its approved byte limit. A supported, permitted candidate above that limit
refutes the soundness part of the parent's effective restriction. -/
theorem to_allocation_limit {before after : S} {event : E} {history : List E} {site : Site} {dim : D}
    (bad : MemoryAllocationWithExcessiveSizeValue m call resource bound)
    (prior : TransitionSystem.Runs p.control.protocol.step p.control.initial history before)
    (step : p.control.protocol.step before event after)
    (allocation : p.control.allocation before event after resource)
    (limited : p.control.limited resource) (reusable : p.reusable resource)
    (scope : p.control.protocol.inScope after resource)
    (aligned : ∀ actor size bytes, m.supplied call actor size → m.untrusted call actor →
      m.operandFrom call size resource bytes → m.obtained call resource bytes →
      p.allocatesFor before event after resource actor site ∧ p.required site actor resource dim bound ∧
      ∃ v, p.supported site actor resource dim v ∧ p.permits before event after dim v ∧ p.quantity v dim = bytes) :
    AllocationWithoutIntendedLimits p := by
  obtain ⟨actor, size, bytes, input, outside, operand, done, excess⟩ := bad
  obtain ⟨onBehalf, required, v, supported, allowed, quantity⟩ := aligned actor size bytes input outside operand done
  refine ⟨history, before, event, after, resource, actor, site, dim, bound, prior, step, allocation,
    onBehalf, limited, reusable, scope, required, ?_⟩
  intro effective
  exact Nat.not_lt_of_ge (quantity ▸ effective.2 v supported allowed) excess

theorem independent_limit (bad : MemoryAllocationWithExcessiveSizeValue m call resource bound)
    (unrestricted : ∀ s a r d n, ¬ p.required s a r d n) :
    MemoryAllocationWithExcessiveSizeValue m call resource bound ∧ ¬ AllocationWithoutIntendedLimits p := by
  refine ⟨bad, ?_⟩
  rintro ⟨_, _, _, _, r, a, s, d, n, _, _, _, _, _, _, _, req, _⟩
  exact unrestricted s a r d n req

end CWE.MemorySizeInput
