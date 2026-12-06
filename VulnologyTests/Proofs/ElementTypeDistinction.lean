import Vulnology.CWE.ElementTypeDistinction

namespace VulnologyTests.Proofs.ElementTypeDistinction

theorem case_351_missing_distinction : (
open CWE in InsufficientTypeDistinction (⟨false,none,true,false⟩ : DistinctionObservation Bool Bool) [false,true] (· = true)
) :=
by decide

theorem case_351_one_kind_is_not_a_distinction : (
open CWE in ¬ InsufficientTypeDistinction (⟨(),none,true,false⟩ : DistinctionObservation Unit Bool) [()] (· = true)
) :=
by decide

theorem case_351_insufficient_without_consequence : (
open CWE in ¬ InsufficientTypeDistinction (⟨false,some true,false,false⟩ : DistinctionObservation Bool Bool) [false,true] (· = true)
) :=
by decide

theorem case_351_independent_insecure_behavior : (
open CWE in ∀ {K E : Type} (o : DistinctionObservation K E) (kinds : List K) (p : E → Prop), p o.correctedEffect → ¬ InsufficientTypeDistinction o kinds p
) :=
@CWE.typeDistinction_unrelated

end VulnologyTests.Proofs.ElementTypeDistinction
