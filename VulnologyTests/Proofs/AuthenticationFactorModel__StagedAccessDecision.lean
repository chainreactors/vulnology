import Vulnology.CWE.AuthenticationFactorModel
import Vulnology.CWE.StagedAccessDecision

namespace VulnologyTests.Proofs.AuthenticationFactorModel__StagedAccessDecision

theorem case_308_to_654_single_factor_basis_determines_the_final_gate : (
open CWE CWE.StagedAccessDecision in ∀ {S F K : Type} (m : AuthenticationFactors S F K) site (run : Gate) (w : Workload),
  (∀ basis first, m.sufficient site basis → first ∈ basis → (∀ f, f ∈ basis → m.kind site f = m.kind site first) →
    ∃ cases : Bool → Prop, (∃ c, cases c) ∧ ((∀ c, cases c) ∨ majority w cases) ∧
      ∀ c, cases c → ∀ v, run c v = v .primary) →
  SingleFactorAuthentication m site → RelianceOnSingleFactorInSecurityDecision (review run w) () ()
) :=
by
  intro S F K m site run w binds
  rintro ⟨_, _, _, basis, sufficient, first, member, oneKind⟩
  obtain ⟨cases, inhabited, covered, determines⟩ := binds basis first sufficient member oneKind
  exact CWE.StagedAccessDecision.primary_on_reviewed_cases w cases inhabited covered determines

end VulnologyTests.Proofs.AuthenticationFactorModel__StagedAccessDecision
