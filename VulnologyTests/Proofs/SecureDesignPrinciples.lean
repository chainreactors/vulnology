import Vulnology.CWE.SecureDesignPrinciples

namespace VulnologyTests.Proofs.SecureDesignPrinciples

theorem case_657_established_rule_and_sites : (
open CWE CWE.Conventions CWE.SecureDesign in
∀ {A S F : Type} (a : Assessment A S F) (established : Rule A S F → Prop), ViolationOfSecureDesignPrinciples a established ↔ ∃ rule ∈ a.approved, established rule ∧ ∃ sites, rule.check a.artifact = .ok sites ∧ sites ≠ []
) :=
@CWE.SecureDesign.violation_iff

theorem case_657_failed_inspection : (
open CWE CWE.Conventions CWE.SecureDesign in
∀ {A S F : Type} {rule : Rule A S F} {artifact reason}, rule.check artifact = .error reason → ¬ underPrinciple rule artifact ∧ ¬ rule.conforms artifact
) :=
@CWE.SecureDesign.failed_inspection

theorem case_657_ordinary_rules : (
open CWE CWE.Conventions CWE.SecureDesign in
∀ {A S F : Type} (a : Assessment A S F) (established : Rule A S F → Prop), (∀ rule ∈ a.approved, ¬ established rule) → ¬ ViolationOfSecureDesignPrinciples a established
) :=
@CWE.SecureDesign.unestablished_rules

end VulnologyTests.Proofs.SecureDesignPrinciples
