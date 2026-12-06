import Vulnology.CWE.DistinctionObservation

namespace CWE

/-- For the actual state of the product, an explicit different state is assumed
and the resulting operation is incorrect in a security-relevant respect. The
same operation error is absent under correct perception of the internal state. -/
def IncompleteInternalStateDistinction {State Operation : Type} (o : DistinctionObservation State Operation)
    (incorrect : State → Operation → Prop) (securityRelevant : Operation → Prop) : Prop :=
  o.assumed.isSome = true ∧ o.assumed ≠ some o.actual ∧ incorrect o.actual o.effect ∧
    securityRelevant o.effect ∧ ¬ incorrect o.actual o.correctedEffect

instance {State Operation : Type} [DecidableEq State] (o : DistinctionObservation State Operation)
    (incorrect : State → Operation → Prop) (securityRelevant : Operation → Prop)
    [∀ s, DecidablePred (incorrect s)] [DecidablePred securityRelevant] :
    Decidable (IncompleteInternalStateDistinction o incorrect securityRelevant) := by
  unfold IncompleteInternalStateDistinction
  infer_instance

theorem internalState_wrong_assumption {S A : Type} {o : DistinctionObservation S A}
    {incorrect securityRelevant} (h : IncompleteInternalStateDistinction o incorrect securityRelevant) :
    ∃ state, o.assumed = some state ∧ state ≠ o.actual := by
  rcases eq : o.assumed with _ | assumed
  · have present := h.1
    simp [eq] at present
  · exact ⟨assumed, rfl, fun same => h.2.1 (eq.trans (congrArg some same))⟩

end CWE
