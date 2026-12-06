import Vulnology.CWE.VariableScopeStandard

namespace VulnologyTests.Proofs.VariableScopeStandard

theorem case_1126_approved_development_rule : (
open CWE in ∀ (m : CodingStandards.Model (VariableScope Nat Nat) Nat Empty)
(r : Conventions.Rule (VariableScope Nat Nat) Nat Empty) (encloses covers : Nat → Nat → Bool)
(locate : VariableScope Nat Nat → Nat), r ∈ m.assessment.approved → m.isDevelopmentRule r →
(∀ v, r.check v = .ok (if DeclarationOfVariableWithUnnecessarilyWideScope v encloses covers then [locate v] else [])) →
DeclarationOfVariableWithUnnecessarilyWideScope m.assessment.artifact encloses covers → ImproperAdherenceToCodingStandards m
) :=
CWE.VariableScope.implies_codingStandards

end VulnologyTests.Proofs.VariableScopeStandard
