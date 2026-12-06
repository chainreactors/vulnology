import Vulnology.CWE.StateDistinctionResource

namespace VulnologyTests.Proofs.StateDistinctionResource

theorem case_372_reached_uncontrolled_operation : (
open CWE in ∀ {S A Machine E R : Type} (o : DistinctionObservation S A)
    (incorrect : S → A → Prop) (securityRelevant : A → Prop) (p : ResourceProtocol Machine E R)
    (initial here : Machine) (trace : List E) (resource : R)
    (_executed : TransitionSystem.Runs p.step initial trace here) (_scope : p.inScope here resource)
    (_control : p.controlled here resource → securityRelevant o.effect → ¬ incorrect o.actual o.effect)
    (_bad : IncompleteInternalStateDistinction o incorrect securityRelevant), ImproperResourceControl p initial
) :=
@CWE.InternalState.uncontrolled_operation

theorem case_372_independent_resource_invariant : (
open CWE in ∃ (o : DistinctionObservation Bool Bool) (p : ResourceProtocol Unit Unit Unit),
      IncompleteInternalStateDistinction o (fun s a => s ≠ a) (· = true) ∧ ¬ ImproperResourceControl p ()
) :=
@CWE.InternalState.independent_resource

end VulnologyTests.Proofs.StateDistinctionResource
