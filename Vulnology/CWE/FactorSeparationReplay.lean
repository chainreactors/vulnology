import Vulnology.CWE.FactorSeparationDesign
import Vulnology.CWE.StagedAccessReplay

namespace CWE.StagedAccessReplay

open SecureDesign StagedAccessDecision StagedAccessDecision.Separation

theorem step_up_design_scope {read : Bool → Option Bool → Except Error Bool}
    (complete : ∀ p a, read p a = .ok (p && a.all id)) :
    ∃ gate, observes read id gate ∧ ∀ w : Workload, w.weight true < w.weight false →
      RelianceOnSingleFactorInSecurityDecision (review gate w) () () ∧
      underPrinciple (principle (fun _ => true)) gate ∧ ¬ underPrinciple (principle id) gate := by
  refine ⟨stepUp, gate_of_outcomes complete id, ?_⟩
  intro w more
  obtain ⟨single, narrow⟩ := step_up_only_requirement more
  exact ⟨single, single_factor_violates_pair_requirement single, narrow⟩

end CWE.StagedAccessReplay
