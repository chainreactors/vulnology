import Vulnology.CWE.FactorSeparationDesign

namespace VulnologyTests.Proofs.FactorSeparationDesign

theorem case_654_separation_required : (
open CWE CWE.SecureDesign CWE.StagedAccessDecision CWE.StagedAccessDecision.Separation in
∀ {run : Gate} {w : Workload}, RelianceOnSingleFactorInSecurityDecision (review run w) () () → underPrinciple (principle (fun _ => true)) run
) :=
@CWE.StagedAccessDecision.Separation.single_factor_violates_pair_requirement

theorem case_654_separation_step_up_only : (
open CWE CWE.SecureDesign CWE.StagedAccessDecision CWE.StagedAccessDecision.Separation in
∀ {w : Workload}, w.weight true < w.weight false → RelianceOnSingleFactorInSecurityDecision (review stepUp w) () () ∧ ¬ underPrinciple (principle id) stepUp
) :=
@CWE.StagedAccessDecision.Separation.step_up_only_requirement

end VulnologyTests.Proofs.FactorSeparationDesign
