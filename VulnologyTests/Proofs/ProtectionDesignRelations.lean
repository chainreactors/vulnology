import Vulnology.CWE.ProtectionDesignRelations

namespace VulnologyTests.Proofs.ProtectionDesignRelations

theorem case_637_to_657 : (
open CWE CWE.SecurityUsability CWE.ProtectionDesign in ∀ {S D G Artifact Failure : Type} {design : MechanismChoice S D G} {s actual goal} {m : Conventions.Assessment Artifact S Failure} {established : Conventions.Rule Artifact S Failure → Prop} {rule}, UnnecessaryComplexityInProtectionMechanism design s actual goal → rule ∈ m.approved → established rule → (UnnecessaryComplexityInProtectionMechanism design s actual goal → ∃ sites, rule.check m.artifact = .ok sites ∧ s ∈ sites) → ViolationOfSecureDesignPrinciples m established
) :=
CWE.ProtectionDesign.to_design

theorem case_655_to_657 : (
open CWE CWE.SecurityUsability CWE.ProtectionDesign in ∀ {S U Artifact Failure : Type} {protects : S → Prop} {h : HumanFactors S U} {s u} {m : Conventions.Assessment Artifact S Failure} {established : Conventions.Rule Artifact S Failure → Prop} {rule}, InsufficientPsychologicalAcceptability protects h s u → rule ∈ m.approved → established rule → (InsufficientPsychologicalAcceptability protects h s u → ∃ sites, rule.check m.artifact = .ok sites ∧ s ∈ sites) → ViolationOfSecureDesignPrinciples m established
) :=
CWE.ProtectionDesign.to_design

theorem case_637_655_other_principle : (
open CWE CWE.SecurityUsability CWE.ProtectionDesign in ∃ (m : MechanismChoice Unit Unit Unit) (h : HumanFactors Unit Unit), SecureDesign.underPrinciple (Conventions.reportedRule "other requirement" .general (fun _ : Unit => [()])) () ∧ ¬ UnnecessaryComplexityInProtectionMechanism m () () () ∧ ¬ InsufficientPsychologicalAcceptability (fun _ => True) h () ()
) :=
CWE.ProtectionDesign.other_principle

theorem case_655_to_693 : (
open CWE CWE.SecurityUsability CWE.ProtectionDesign in ∀ {S U T C : Type} {protects : S → Prop} {h : HumanFactors S U} {s u}, InsufficientPsychologicalAcceptability protects h s u → ∀ (m : Protection S T C) (t : T), m.required s t → (h.response s u → ¬ m.Covered s t) → ProtectionMechanismFailure m s t
) :=
CWE.ProtectionDesign.usability_to_693

theorem case_655_effective_defense : (
open CWE CWE.SecurityUsability CWE.ProtectionDesign in ∀ {S U T C : Type} {protects : S → Prop} {h : HumanFactors S U} {s u}, InsufficientPsychologicalAcceptability protects h s u → ∀ {m : Protection S T C} {c t}, m.definedFor c t → m.applied c s → m.sufficient c s t → InsufficientPsychologicalAcceptability protects h s u ∧ ¬ ProtectionMechanismFailure m s t
) :=
CWE.ProtectionDesign.usability_with_effective_defense

end VulnologyTests.Proofs.ProtectionDesignRelations
