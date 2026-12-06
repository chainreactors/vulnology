import Vulnology.CWE.CWE675SingleOperation
import Vulnology.CWE.CWE1341MultipleReleases
import Vulnology.CWE.ResourceReleaseRules

namespace CWE

/-- The close invocation itself is the counted operation. The context ends at
the selected call and starts after the last successful open for its subject. -/
abbrev ReleaseCalls.context (c : ReleaseCalls R T) (last : T) (onceOnly : R → Prop) :
    OperationContext R Unit T where
  onceOnly r _ := onceOnly r
  performs r _ t := c.attempted r t ∧ (t = last ∨ c.SinceOpen r t last)

theorem repeatedRelease_context_iff (c : ReleaseCalls R T) (r : R) (last : T) (onceOnly : R → Prop) :
    MultipleOperationsInSingleOperationContext (c.context last onceOnly) r () last ↔
      onceOnly r ∧ MultipleReleasesOfSameResourceOrHandle c r last := by
  constructor
  · rintro ⟨rule, ⟨attempt, _⟩, first, ne, prev, eq | since⟩
    · exact False.elim (ne eq)
    · exact ⟨rule, attempt, first, prev, since⟩
  · rintro ⟨rule, attempt, first, prev, since⟩
    refine ⟨rule, ⟨attempt, Or.inl rfl⟩, first, ?_, prev, Or.inr since⟩
    rintro rfl
    exact c.irreflexive _ since.1

/-- Free calls and intervening opens must be interpreted on the same allocation
lifetime and occurrence order as the release protocol. -/
theorem doubleFree_with_callBinding_implies_repeatedRelease
    {m : MemoryManagement R T A} (c : ReleaseCalls R T) {r : R} {last : T}
    (double : DoubleFree m r last)
    (bindCall : ∀ t a, m.freeCall r t a → c.attempted r t)
    (sameLifetime : ∀ first a, m.freeCall r first a → m.freeCall r last a →
      m.release.history.before first last → c.SinceOpen r first last) :
    MultipleReleasesOfSameResourceOrHandle c r last := by
  obtain ⟨_, _, first, _, a, _, _, prev, prior, finalCall⟩ := double
  exact ⟨bindCall _ _ finalCall, first, bindCall _ _ prev, sameLifetime first a prev finalCall prior⟩

end CWE
