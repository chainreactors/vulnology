import VulnologyExamples.AuthenticationFactorExamples
import Vulnology.CWE.StagedAccessDecision

namespace VulnologyTests.Proofs.AuthenticationFactorExamples__StagedAccessDecision

theorem case_308_single_factor_route_confined_to_minority_mode : (
open CWE CWE.AuthenticationFactorExamples CWE.StagedAccessDecision in ∀ w : Workload,
  w.weight false ≤ w.weight true →
  SingleFactorAuthentication (factors AuthenticationFactorProtocol.singleFactor) AuthenticationExamples.authentic ∧
    (∀ v, stepUp false v = v .primary) ∧ ¬ RelianceOnSingleFactorInSecurityDecision (review stepUp w) () ()
) :=
open CWE CWE.AuthenticationFactorExamples CWE.StagedAccessDecision in
  fun w minority => ⟨single_factor_is_308, fun _ => rfl, fun bad => Nat.not_lt_of_ge minority ((predominant_iff w).mp bad)⟩

end VulnologyTests.Proofs.AuthenticationFactorExamples__StagedAccessDecision
