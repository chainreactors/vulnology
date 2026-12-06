import Vulnology.CWE.CWE799InteractionFrequency
import Vulnology.CWE.CWE691ControlFlowManagement
import Vulnology.CWE.CountedPathEntries

namespace CWE

/-- Each counted interaction reaches the controlled entry in its own segment.
The approved path is evaluated over the ordered concatenation of those segments. -/
theorem excessive_interactions_reach_unexpected_path [DecidableEq L]
    {m : InteractionFrequency A C E} {f : ControlFlow.Model C A Unit L} {a c}
    (entry : L) (steps : E → List L) (scope : f.inScope c) (specified : f.specified c a ())
    (reached : f.performs c a () ((m.events c).flatMap steps))
    (enters : ∀ e ∈ m.events c, m.counts a c e = true → entry ∈ steps e)
    (approved : ∀ path limit, m.maximum a c = some limit → f.conforms c a () path → path.count entry ≤ limit)
    (excess : ImproperControlOfInteractionFrequency m a c) : InsufficientControlFlowManagement f c := by
  obtain ⟨_, limit, bound, over⟩ := excess
  have lower := counted_entries_le_path (m.events c) (m.counts a c) steps entry enters
  exact ⟨scope, a, (), _, specified, reached, fun ok =>
    (Nat.not_lt_of_ge (Nat.le_trans lower (approved _ limit bound ok))) over⟩

end CWE
