import Vulnology.CWE.InternalStateDistinction

namespace VulnologyTests.Proofs.InternalStateDistinction

theorem case_372_assumes_different_state : (
open CWE in ∀ {S A : Type} {o : DistinctionObservation S A} {incorrect : S → A → Prop} {securityRelevant : A → Prop}, IncompleteInternalStateDistinction o incorrect securityRelevant → ∃ s, o.assumed = some s ∧ s ≠ o.actual
) :=
@CWE.internalState_wrong_assumption

theorem case_372_no_assumed_state : (
open CWE in ¬ IncompleteInternalStateDistinction (⟨false,none,true,false⟩ : DistinctionObservation Bool Bool) (fun s a => s ≠ a) (· = true)
) :=
by decide

theorem case_372_ordinary_wrong_operation : (
open CWE in ¬ IncompleteInternalStateDistinction (⟨false,some true,true,false⟩ : DistinctionObservation Bool Bool) (fun s a => s ≠ a) (fun _ => False)
) :=
by decide

end VulnologyTests.Proofs.InternalStateDistinction
