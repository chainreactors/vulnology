import Vulnology.CWE.ProtectionEconomy
import Vulnology.CWE.ProtectionAcceptability
import Vulnology.CWE.SecureDesignPrinciples
import Vulnology.CWE.ProtectionMechanism

namespace CWE.ProtectionDesign

/-- The host approves the principle independently of the individual finding.
The design inspection must report the same site on the assessed artifact. -/
theorem to_design {finding : Prop} {m : Conventions.Assessment Artifact Site Failure}
    {established rule} {s : Site} (issue : finding) (approved : rule ∈ m.approved) (principle : established rule)
    (reported : finding → ∃ sites, rule.check m.artifact = .ok sites ∧ s ∈ sites) :
    ViolationOfSecureDesignPrinciples m established := by
  obtain ⟨sites, checked, member⟩ := reported issue
  exact (SecureDesign.violation_iff _ _).mpr ⟨rule, approved, principle, sites, checked,
    fun empty => by simp [empty] at member⟩

/-- A usability burden does not by itself establish a failed defense. All
admissible defenses on the same required path and threat must lack coverage. -/
theorem usability_to_693 {protects : S → Prop} {h : SecurityUsability.HumanFactors S U} {s u}
    (issue : InsufficientPsychologicalAcceptability protects h s u) (m : Protection S T C) (t : T)
    (needed : m.required s t) (uncovered : h.response s u → ¬ m.Covered s t) :
    ProtectionMechanismFailure m s t := ⟨needed, uncovered issue.2⟩

theorem usability_with_effective_defense {protects : S → Prop} {h : SecurityUsability.HumanFactors S U}
    {s u} (issue : InsufficientPsychologicalAcceptability protects h s u)
    {m : Protection S T C} {c t} (defined : m.definedFor c t) (used : m.applied c s) (works : m.sufficient c s t) :
    InsufficientPsychologicalAcceptability protects h s u ∧ ¬ ProtectionMechanismFailure m s t :=
  ⟨issue, Protection.effective defined used works⟩

theorem other_principle :
    ∃ (m : MechanismChoice Unit Unit Unit) (h : SecurityUsability.HumanFactors Unit Unit),
      SecureDesign.underPrinciple (Conventions.reportedRule "other requirement" .general (fun _ : Unit => [()])) () ∧
      ¬ UnnecessaryComplexityInProtectionMechanism m () () () ∧
      ¬ InsufficientPsychologicalAcceptability (fun _ => True) h () () := by
  let m : MechanismChoice Unit Unit Unit := ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ _ => True,
    fun _ _ _ => False⟩
  let h : SecurityUsability.HumanFactors Unit Unit := ⟨fun _ _ => True, fun _ _ _ => True, fun _ _ _ _ _ => False⟩
  exact ⟨m, h, (SecureDesign.reported_iff _ _ _).mpr (by decide),
    MechanismChoice.necessary (m := m) (fun _ _ _ _ => id),
    SecurityUsability.no_encouragement (h := h) (fun _ _ _ _ => id)⟩

end CWE.ProtectionDesign
