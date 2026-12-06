import Vulnology.CWE.AlgorithmicGrowth

namespace VulnologyTests.Proofs.AlgorithmicGrowth

theorem case_407_permitted_envelope : (
open CWE in ∀ {I : Type} {m : AlgorithmWork I} {p : GrowthRequirement} {bound : Nat → Nat}, p.permits bound → ∀ {eligible : I → Nat → Prop}, (∀ i w, m.incurred i w → eligible i w → w ≤ bound (m.size i)) → ¬ m.overruns p eligible
) :=
@CWE.AlgorithmWork.bounded

theorem case_407_without_reachable_harm : (
open CWE in ∀ {I : Type} {m : AlgorithmWork I} {p : GrowthRequirement} {e : PerformanceExposure I}, (∀ i w, m.incurred i w → e.inducible i w → ¬ e.canImpair i w) → ¬ InefficientAlgorithmicComplexity m p e
) :=
@CWE.AlgorithmWork.no_exposure

theorem case_407_overrun_requires_real_work : (
open CWE in ∀ {I : Type} {m : AlgorithmWork I} {p : GrowthRequirement} {eligible : I → Nat → Prop}, m.overruns p eligible → ∃ i w, m.incurred i w ∧ eligible i w
) :=
@CWE.AlgorithmWork.overrun_has_execution

end VulnologyTests.Proofs.AlgorithmicGrowth
