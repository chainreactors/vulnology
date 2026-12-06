import Vulnology.CWE.CloneResult
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.CloneBody

/-- To infer loss of resource control, the same nondelegated return must
actually be reached and must lose an in-scope resource invariant. -/
theorem uncontrolled_return {S State Event Resource : Type} (m : CloneBody S) (p : ResourceProtocol State Event Resource)
    (initial : State)
    (execution : ∀ r ∈ m.returns, r.producer ∉ r.superCloneResults →
      ∃ (events : List Event) (final : State) (resource : Resource), TransitionSystem.Runs p.step initial events final ∧
        p.inScope final resource ∧ ¬ p.controlled final resource)
    (bad : CloneMethodWithoutSuperClone m) : ImproperResourceControl p initial := by
  obtain ⟨_, r, member, missing⟩ := bad
  obtain ⟨events, final, resource, ran, scope, lost⟩ := execution r member missing
  exact ⟨events, final, ran, fun safe => lost (safe resource scope)⟩

theorem controlled_copy :
    ∃ (m : CloneBody Nat) (p : ResourceProtocol Unit Unit Unit),
      CloneMethodWithoutSuperClone m ∧ ¬ ImproperResourceControl p () := by
  refine ⟨_, ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ => True⟩, discarded_result.1, ?_⟩
  rintro ⟨_, _, _, lost⟩
  exact lost (fun _ _ => trivial)

end CWE.CloneBody
