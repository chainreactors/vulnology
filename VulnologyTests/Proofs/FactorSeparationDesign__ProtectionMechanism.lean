import Vulnology.CWE.FactorSeparationDesign
import Vulnology.CWE.ProtectionMechanism

namespace VulnologyTests.Proofs.FactorSeparationDesign__ProtectionMechanism

theorem case_654_to_693_control_requiring_two_verifiers_in_each_mode : (
open CWE CWE.StagedAccessDecision CWE.StagedAccessDecision.Separation in ∀ {T D : Type} (run : Gate) (w : Workload)
    (defense : Protection Unit T D) threat,
  defense.required () threat →
  (∀ d, defense.definedFor d threat → defense.applied d () → defense.sufficient d () threat →
    ∀ mode, grantsWithoutPair run mode = false) →
  RelianceOnSingleFactorInSecurityDecision (review run w) () () → ProtectionMechanismFailure defense () threat
) :=
by
  intro T D run w defense threat required assured reliance
  obtain ⟨mode, _, grants⟩ := (CWE.StagedAccessDecision.Separation.review_iff _ _).mp
    (CWE.StagedAccessDecision.Separation.single_factor_violates_pair_requirement reliance)
  apply CWE.Protection.failure_of_unmet_requirement required (fun d declared applied sufficient => assured d declared applied sufficient mode)
  intro absent
  exact Bool.noConfusion (grants.symm.trans absent)

theorem case_654_majority_single_factor_with_paired_step_up_protection : (
open CWE CWE.StagedAccessDecision CWE.StagedAccessDecision.Separation in ∀ w : Workload,
  w.weight true < w.weight false →
  let defense := Protection.single (fun _ : Unit => True) (fun _ => True) (fun _ => grantsWithoutPair stepUp true = false)
  RelianceOnSingleFactorInSecurityDecision (review stepUp w) () () ∧ ¬ ProtectionMechanismFailure defense () ()
) :=
open CWE CWE.StagedAccessDecision in fun w more => ⟨(predominant_iff w).mpr more, Protection.effective (c := ()) trivial trivial rfl⟩

end VulnologyTests.Proofs.FactorSeparationDesign__ProtectionMechanism
