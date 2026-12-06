import Vulnology.CWE.VulnerableDependency

namespace VulnologyTests.Proofs.VulnerableDependency

theorem case_1395_known_affected_dependency : (
open CWE CWE.VulnerableDependency in ∀ {S B C : Type} (r : Review S B C), DependencyOnVulnerableThirdPartyComponent r ↔ r.use.included ∧ r.thirdParty r.use.supplier = true ∧ ∃ a ∈ r.findings, a.knownAt r.asOf = true ∧ a.affects r.use.component r.context = true
) :=
CWE.VulnerableDependency.exact_advisory

theorem case_1395_first_party : (
open CWE CWE.VulnerableDependency in ∀ {S B C : Type} {r : Review S B C}, r.thirdParty r.use.supplier = false → ¬ DependencyOnVulnerableThirdPartyComponent r
) :=
CWE.VulnerableDependency.first_party

theorem case_1395_not_a_dependency : (
open CWE CWE.VulnerableDependency in ∀ {S B C : Type} {r : Review S B C}, ¬ r.use.included → ¬ DependencyOnVulnerableThirdPartyComponent r
) :=
CWE.VulnerableDependency.no_dependency

theorem case_1395_outside_reviewed_issues : (
open CWE CWE.VulnerableDependency in ∀ {S B C : Type} {r : Review S B C}, (∀ a ∈ r.findings, a.knownAt r.asOf = true → a.affects r.use.component r.context = false) → ¬ DependencyOnVulnerableThirdPartyComponent r
) :=
CWE.VulnerableDependency.outside_review

theorem case_1395_to_1357 : (
open CWE CWE.VulnerableDependency in ∀ {S B C E : Type} {r : Review S B C} {t : ComponentTrust B E} {e}, DependencyOnVulnerableThirdPartyComponent r → t.compositeUse r.use.component → t.expects r.use.component e → (t.sufficient r.use.component e → r.affected = false) → RelianceOnInsufficientlyTrustworthyComponent t r.use.component
) :=
CWE.VulnerableDependency.to_1357

theorem case_1395_other_assurance_expectation : (
open CWE CWE.VulnerableDependency in ∀ {S B C E : Type} {r : Review S B C} {t : ComponentTrust B E}, DependencyOnVulnerableThirdPartyComponent r → (∀ e, t.expects r.use.component e → t.sufficient r.use.component e) → DependencyOnVulnerableThirdPartyComponent r ∧ ¬ RelianceOnInsufficientlyTrustworthyComponent t r.use.component
) :=
CWE.VulnerableDependency.other_expectation

theorem case_1395_to_657 : (
open CWE CWE.VulnerableDependency in ∀ {S B C A F : Type} {r : Review S B C} {m : Conventions.Assessment A B F} {rule} {established}, DependencyOnVulnerableThirdPartyComponent r → rule ∈ m.approved → established rule → (DependencyOnVulnerableThirdPartyComponent r → ∃ sites, rule.check m.artifact = .ok sites ∧ r.use.component ∈ sites) → ViolationOfSecureDesignPrinciples m established
) :=
CWE.VulnerableDependency.to_657

theorem case_1395_no_established_principle : (
open CWE CWE.VulnerableDependency in ∀ {S B C A F : Type} {r : Review S B C} {m : Conventions.Assessment A B F} {established}, DependencyOnVulnerableThirdPartyComponent r → (∀ rule ∈ m.approved, ¬ established rule) → DependencyOnVulnerableThirdPartyComponent r ∧ ¬ ViolationOfSecureDesignPrinciples m established
) :=
CWE.VulnerableDependency.no_principle

end VulnologyTests.Proofs.VulnerableDependency
