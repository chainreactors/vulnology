import Vulnology.CWE.SecureDesignPrinciples
import Vulnology.Mod.CodingStandards

namespace CWE.SecureDesign

theorem implies_coding_violation (model : CodingStandards.Model Artifact Site Failure)
    (established : Conventions.Rule Artifact Site Failure → Prop)
    (coding : ∀ rule ∈ model.assessment.approved, established rule → model.isDevelopmentRule rule) :
    ViolationOfSecureDesignPrinciples model.assessment established →
      ImproperAdherenceToCodingStandards model :=
  Conventions.Assessment.violatesRules_mono coding

/-- A policy can govern an operational design without prescribing a coding rule. -/
theorem design_only_boundary {rule : Conventions.Rule Artifact Site Failure} {artifact}
    (violated : rule.violated artifact) :
    underPrinciple rule artifact ∧ ¬ ImproperAdherenceToCodingStandards
      (⟨⟨artifact, .design, [rule]⟩, fun _ => False⟩ : CodingStandards.Model Artifact Site Failure) :=
  ⟨(underPrinciple_iff _ _).mpr violated,
    CodingStandards.no_development_rules_excludes_attribution (fun _ _ => id)⟩

end CWE.SecureDesign
