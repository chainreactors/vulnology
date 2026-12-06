import Vulnology.CWE.SecureDesignCodingStandards

namespace VulnologyTests.Proofs.SecureDesignCodingStandards

theorem case_657_development_rule : (
open CWE CWE.Conventions CWE.SecureDesign in
∀ {A S F : Type} (m : CodingStandards.Model A S F) (established : Rule A S F → Prop), (∀ rule ∈ m.assessment.approved, established rule → m.isDevelopmentRule rule) → ViolationOfSecureDesignPrinciples m.assessment established → ImproperAdherenceToCodingStandards m
) :=
@CWE.SecureDesign.implies_coding_violation

theorem case_657_design_only : (
open CWE CWE.Conventions CWE.SecureDesign in
∀ {A S F : Type} {r : Rule A S F} {a}, r.violated a → underPrinciple r a ∧ ¬ ImproperAdherenceToCodingStandards (⟨⟨a, .design, [r]⟩, fun _ => False⟩ : CodingStandards.Model A S F)
) :=
@CWE.SecureDesign.design_only_boundary

end VulnologyTests.Proofs.SecureDesignCodingStandards
