import Vulnology.CWE.SingleFactorDecision

namespace VulnologyTests.Proofs.SingleFactorDecision

theorem case_654_constant_or_absent : (
open CWE in
∀ {S C F V R : Type} {m : AccessDecision S C F V R} {s r}, (∀ c x y, m.inputs.feasible (s,c) x → m.inputs.feasible (s,c) y → m.inputs.check (s,c) x = m.inputs.check (s,c) y) → ¬ RelianceOnSingleFactorInSecurityDecision m s r
) :=
@CWE.constant_access_excludes_single_factor

end VulnologyTests.Proofs.SingleFactorDecision
