import Vulnology.CWE.InternalStateDistinction
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.InternalState

/-- The incorrect operation occurred in the reached state and violated the
resource's own control obligation there. Other protected resources need not be affected. -/
theorem uncontrolled_operation {S A Machine E R : Type} (o : DistinctionObservation S A)
    (incorrect : S → A → Prop) (securityRelevant : A → Prop) (p : ResourceProtocol Machine E R)
    (initial here : Machine) (trace : List E) (resource : R)
    (executed : TransitionSystem.Runs p.step initial trace here) (scope : p.inScope here resource)
    (control : p.controlled here resource → securityRelevant o.effect → ¬ incorrect o.actual o.effect)
    (bad : IncompleteInternalStateDistinction o incorrect securityRelevant) : ImproperResourceControl p initial :=
  ⟨trace, here, executed, fun safe => control (safe resource scope) bad.2.2.2.1 bad.2.2.1⟩

theorem independent_resource :
    ∃ (o : DistinctionObservation Bool Bool) (p : ResourceProtocol Unit Unit Unit),
      IncompleteInternalStateDistinction o (fun s a => s ≠ a) (· = true) ∧ ¬ ImproperResourceControl p () := by
  refine ⟨⟨false,some true,true,false⟩, ⟨fun _ _ _ => True,fun _ _ => True,fun _ _ => True⟩, by decide, ?_⟩
  rintro ⟨_,_,_,lost⟩
  exact lost (fun _ _ => trivial)

end CWE.InternalState
